mod ind;
mod kind;
mod utils;
mod worker;

use super::{Ric3Config, cache::Ric3Proj, yosys::Yosys};
use crate::{cli::cache::DutHash, logger_init};
use anyhow::Ok;
use btor::Btor;
use chrono::TimeDelta;
use clap::Subcommand;
use giputils::{
    file::{create_dir_if_not_exists, recreate_dir, remove_if_exists},
    logger::with_log_level,
};
use log::{LevelFilter, info};
use rIC3::{
    Engine, McResult,
    bmc::{BMC, BMCConfig},
    frontend::{Frontend, btor::BtorFrontend},
    transys::{Transys, certify::Restore},
    wltransys::{bitblast::BitblastMap, symbol::WlTsSymbol},
};
use ratatui::crossterm::style::Stylize;
use serde::{Deserialize, Serialize};
use std::{env, fs, sync::Arc, time::{Duration, Instant}};
use utils::CIllStat;
use worker::{Worker, WorkerId, WorkerStage, supervise};

#[derive(Subcommand, Debug, Clone)]
pub enum CIllCommands {
    /// Check all the properties
    Check,

    /// Abort generated CTI
    Abort,

    /// Select porperty that not inductive to generate CTI
    Select { id: usize },

    /// Set induction depth (default: 3) and abort any active CTI
    SetIndDepth {
        /// Number of induction transitions (must be positive)
        num: usize,
    },
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
enum CIllPhase {
    Check,
    Block(String),
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq, Eq)]
struct CIllState {
    phase: CIllPhase,
    ind_depth: usize,
}

impl Default for CIllState {
    fn default() -> Self {
        Self {
            phase: CIllPhase::Check,
            ind_depth: 3,
        }
    }
}

impl Ric3Proj {
    fn get_cill_state(&self) -> anyhow::Result<CIllState> {
        let p = self.path("cill/state.ron");
        if p.exists() {
            let state: CIllState = ron::from_str(&fs::read_to_string(p)?)?;
            anyhow::ensure!(state.ind_depth > 0, "CIll induction depth must be positive");
            Ok(state)
        } else {
            Ok(CIllState::default())
        }
    }

    fn set_cill_state(&self, s: CIllState) -> anyhow::Result<()> {
        create_dir_if_not_exists(self.path("cill"))?;
        let p = self.path("cill/state.ron");
        fs::write(p, ron::to_string(&s)?)?;
        Ok(())
    }

    fn clear_cti(&self) -> anyhow::Result<()> {
        remove_if_exists(self.path("cill/cti"))?;
        remove_if_exists(self.path("cill/cti.vcd"))?;
        Ok(())
    }
}

pub struct CIll {
    rcfg: Ric3Config,
    rp: Ric3Proj,
    wsym: WlTsSymbol,
    ts: Transys,
    bb_map: BitblastMap,
    ts_rst: Restore,
    btorfe: BtorFrontend,
    res: Vec<bool>,
    ind_depth: usize,
}

impl CIll {
    pub fn new(
        rcfg: Ric3Config,
        rp: Ric3Proj,
        mut btorfe: BtorFrontend,
        ind_depth: usize,
    ) -> anyhow::Result<Self> {
        anyhow::ensure!(ind_depth > 0, "CIll induction depth must be positive");
        create_dir_if_not_exists(rp.path("cill"))?;
        CIllStat::init(&rp)?;
        let (wts, wsym) = btorfe.wts();
        let (mut ts, bb_map) = wts.bitblast_to_ts();
        let mut ts_rst = Restore::new(&ts);
        with_log_level(LevelFilter::Warn, || ts.simplify(&mut ts_rst));
        ts.remove_gate_init(&mut ts_rst);
        assert!(ts_rst.init_var().is_none());
        Ok(Self {
            rcfg,
            rp,
            btorfe,
            wsym,
            ts,
            ts_rst,
            bb_map,
            res: Vec::new(),
            ind_depth,
        })
    }

    fn check_safety(&mut self) -> anyhow::Result<McResult> {
        info!("BMC: Checking correctness of all properties.");
        let bmc_start = Instant::now();
        let steps = [0, 1, 3, 5, 10, 15];
        let model = Arc::new(self.ts.clone());
        let mut workers = Vec::with_capacity(steps.len());
        for (order, step) in steps.into_iter().enumerate() {
            let model = Arc::clone(&model);
            let t = Duration::from_secs(30);
            workers.push(Worker::spawn(WorkerId::Bmc(order), Some(t), move |control| {
                let mut cfg = BMCConfig::default();
                cfg.preproc.scorr = false;
                cfg.preproc.frts = false;
                if step == 0 {
                    cfg.end = 5;
                } else {
                    cfg.time_limit = Some(15);
                    cfg.step = step;
                }
                let mut bmc = BMC::new(cfg, (*model).clone());
                control.set_stage(WorkerStage::Checking);
                let res = bmc.check();
                let result = if res.is_unsafe() {
                    Some((order, res, bmc.witness().into_bl().unwrap()))
                } else {
                    None
                };
                control.set_stage(WorkerStage::Cleanup);
                drop(bmc);
                result
            })?);
        }
        drop(model);
        let mut min_res: Option<(usize, McResult, rIC3::transys::certify::BlWitness)> = None;
        supervise("BMC", workers, |_, candidate| {
            if let Some((order, res, witness)) = candidate {
                let key = (res.into_unsafe().unwrap(), order);
                if min_res.as_ref().is_none_or(|(old_order, old_res, _)| {
                    key < (old_res.into_unsafe().unwrap(), *old_order)
                }) {
                    min_res = Some((order, res, witness));
                }
            }
        })?;

        let cex = self.rp.path("cill/cex");
        let cex_vcd = self.rp.path("cill/cex.vcd");
        remove_if_exists(&cex)?;
        remove_if_exists(&cex_vcd)?;

        let mut stat = CIllStat::load(&self.rp)?;
        stat.bmc_time += TimeDelta::from_std(bmc_start.elapsed())?;
        stat.save(&self.rp)?;

        match min_res {
            Some((_, r, witness)) => {
                self.save_witness(&witness, cex, Some(&cex_vcd))?;
                let name = &self.wsym.prop[witness.bad_id];
                println!(
                    "{}",
                    format!(
                        "A CEX violating {name} was found. VCD generated at {}.",
                        cex_vcd.display()
                    )
                    .red()
                );
                Ok(r)
            }
            None => {
                info!("BMC found no CEX in limited steps.");
                Ok(McResult::Unknown(None))
            }
        }
    }
}

pub fn cill(cmd: CIllCommands) -> anyhow::Result<()> {
    if env::var("RUST_LOG").is_err() {
        // Keep engine logs quiet while supervisor INFO/WARN messages remain
        // visible. No worker changes the process-wide log level.
        // IntervalLogger emits under its own module rather than the engine's.
        unsafe { env::set_var("RUST_LOG", "info,rIC3=warn,giputils::logger=warn") };
    }
    logger_init();
    let rp = Ric3Proj::new()?;
    if let CIllCommands::SetIndDepth { num } = cmd {
        return set_ind_depth(rp, num);
    }
    let rcfg = Ric3Config::from_file("ric3.toml")?;
    let cill_state = rp.get_cill_state()?;
    match cmd {
        CIllCommands::Check => check(rcfg, rp, cill_state),
        CIllCommands::Abort => abort(rcfg, rp, cill_state),
        CIllCommands::Select { id } => select(rcfg, rp, cill_state, id),
        CIllCommands::SetIndDepth { .. } => unreachable!(),
    }
}

fn set_ind_depth(rp: Ric3Proj, num: usize) -> anyhow::Result<()> {
    anyhow::ensure!(num > 0, "CIll induction depth must be positive");
    let mut state = rp.get_cill_state()?;
    if state.ind_depth != num {
        if matches!(state.phase, CIllPhase::Block(_)) {
            rp.clear_cti()?;
            state.phase = CIllPhase::Check;
            println!("Active CTI aborted.");
        }
        // Saved proof results describe which assertions need a CTI at the old
        // depth, so require a fresh check before selecting at the new depth.
        remove_if_exists(rp.path("cill/select.ron"))?;
    }
    state.ind_depth = num;
    rp.set_cill_state(state)?;
    println!("CIll induction depth set to {num}.");
    Ok(())
}

fn check(rcfg: Ric3Config, rp: Ric3Proj, state: CIllState) -> anyhow::Result<()> {
    recreate_dir(rp.path("tmp"))?;
    let dut_hash = rcfg.dut.src_hash()?;
    match rp.check_cached_dut(&dut_hash)? {
        Some(false) => {
            Yosys::generate_btor(&rcfg, rp.path("tmp/dut"))?;
            rp.refresh_cti(&rp.path("dut"), &rp.path("tmp/dut"))?;
            fs::remove_dir_all(rp.path("dut"))?;
            fs::rename(rp.path("tmp/dut"), rp.path("dut"))?;
            rp.cache_dut(&dut_hash)?;
        }
        None => {
            Yosys::generate_btor(&rcfg, rp.path("dut"))?;
            rp.cache_dut(&dut_hash)?;
        }
        Some(true) => (),
    }

    let btor = Btor::from_file(rp.path("dut/dut.btor"));
    let btorfe = BtorFrontend::new(btor);
    let mut cill = CIll::new(rcfg, rp.clone(), btorfe, state.ind_depth)?;

    if !matches!(cill.check_safety()?, McResult::Unknown(_)) {
        return Ok(());
    }

    info!("Checking inductiveness of all properties.");
    if cill.check_inductive()? {
        let stat = CIllStat::load(&rp)?;
        println!("CIll Statistic: {}", stat);
        println!(
            "{}",
            "All properties are inductive. Proof succeeded.".green()
        );
        return Ok(());
    }
    let select_info = SelectInfo {
        res: cill.res.clone(),
        dh: dut_hash,
    };
    cill.rp.save_serde_obj(&select_info, "cill/select.ron")?;
    cill.print_ind_res()?;
    if let CIllPhase::Block(prop) = rp.get_cill_state()?.phase {
        if cill.check_cti()? {
            println!("{}", "The CTI has been successfully blocked.".green());
            rp.clear_cti()?;
        } else {
            println!(
                "{}",
                format!(
                    "The CTI of {prop} has not been blocked yet. {} refreshed.",
                    rp.path("cill/cti.vcd").display()
                )
                .red()
            );
            return Ok(());
        }
    }
    println!(
        "Please run 'ric3 cill select <ID>' to select an non-inductive assertion for CTI generation."
    );
    let mut state = rp.get_cill_state()?;
    state.phase = CIllPhase::Check;
    rp.set_cill_state(state)
}

#[derive(Clone, Deserialize, Serialize)]
struct SelectInfo {
    res: Vec<bool>,
    dh: DutHash,
}

fn select(rcfg: Ric3Config, rp: Ric3Proj, mut state: CIllState, id: usize) -> anyhow::Result<()> {
    if !rp.path("cill/select.ron").exists() {
        println!("Unable to select: `cill check` has not been run. Please run `cill check`.");
        return Ok(());
    }
    if let CIllPhase::Block(p) = &state.phase {
        println!("A CTI for {p} already exists. It has been cleared.");
        rp.clear_cti()?;
        state.phase = CIllPhase::Check;
        rp.set_cill_state(state.clone())?;
    }
    let select_info: SelectInfo = rp.load_serde_obj("cill/select.ron")?;
    if select_info.dh != rcfg.dut.src_hash()? {
        println!("DUT modified, selection cannot proceed. Please re-run the 'check'.");
        state.phase = CIllPhase::Check;
        rp.set_cill_state(state)?;
        return Ok(());
    }
    let rcfg = Ric3Config::from_file("ric3.toml")?;
    assert!(matches!(
        rp.check_cached_dut(&rcfg.dut.src_hash()?)?,
        Some(true)
    ));
    let btor = Btor::from_file(rp.path("dut/dut.btor"));
    let btorfe = BtorFrontend::new(btor);
    let mut cill = CIll::new(rcfg, rp.clone(), btorfe, state.ind_depth)?;
    cill.res = select_info.res;
    if cill.res[id] {
        cill.print_ind_res()?;
        println!(
            "{} is inductive, please select a non-inductive assertion.",
            cill.wsym.prop[id]
        );
        return Ok(());
    }
    let witness = cill.get_cti(id)?;
    cill.save_witness(&witness, rp.path("cill/cti"), Some(rp.path("cill/cti.vcd")))?;
    let name = &cill.wsym.prop[witness.bad_id];
    println!(
        "CTI VCD generated in {}.",
        rp.path("cill/cti.vcd").display()
    );
    state.phase = CIllPhase::Block(name.to_string());
    rp.set_cill_state(state)
}

fn abort(_rcfg: Ric3Config, rp: Ric3Proj, mut state: CIllState) -> anyhow::Result<()> {
    match state.phase {
        CIllPhase::Check => {
            println!("No CTI exists; abort is not required.");
        }
        CIllPhase::Block(_) => {
            rp.clear_cti()?;
            println!("Successfully aborted the CTI.");
            state.phase = CIllPhase::Check;
            rp.set_cill_state(state)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cill_state_defaults_to_depth_three_and_round_trips() {
        let state = CIllState::default();
        assert_eq!(state.ind_depth, 3);
        assert!(matches!(state.phase, CIllPhase::Check));

        let encoded = ron::to_string(&state).unwrap();
        let decoded: CIllState = ron::from_str(&encoded).unwrap();
        assert_eq!(decoded, state);

        let state = CIllState {
            phase: CIllPhase::Block("o_example".to_string()),
            ind_depth: 5,
        };
        let encoded = ron::to_string(&state).unwrap();
        let decoded: CIllState = ron::from_str(&encoded).unwrap();
        assert_eq!(decoded, state);
    }

    #[test]
    fn setting_depth_aborts_cti_and_invalidates_old_selection() {
        let temp = tempfile::tempdir().unwrap();
        let rp = Ric3Proj::with_path(temp.path().to_path_buf());
        create_dir_if_not_exists(rp.path("cill")).unwrap();
        fs::write(rp.path("cill/cti"), "old CTI").unwrap();
        fs::write(rp.path("cill/cti.vcd"), "old VCD").unwrap();
        fs::write(rp.path("cill/select.ron"), "old selection").unwrap();
        rp.set_cill_state(CIllState {
            phase: CIllPhase::Block("o_example".to_string()),
            ind_depth: 3,
        })
        .unwrap();

        set_ind_depth(rp.clone(), 5).unwrap();

        let state = rp.get_cill_state().unwrap();
        assert_eq!(state.ind_depth, 5);
        assert_eq!(state.phase, CIllPhase::Check);
        assert!(!rp.path("cill/cti").exists());
        assert!(!rp.path("cill/cti.vcd").exists());
        assert!(!rp.path("cill/select.ron").exists());
    }
}
