use crate::cli::{
    cache::Ric3Proj,
    cill::{
        CIll, CIllState,
        kind::{CIllKind, CIllKindPreparation},
        utils::CIllStat,
        worker::{Worker, WorkerId, WorkerStage, ic3_hard_limit, release_unused_memory, supervise},
    },
};
use btor::Btor;
use chrono::TimeDelta;
use giputils::hash::GHashMap;
use log::info;
use logicrs::{
    LitVvec, VarSymbols,
    fol::{self, BvTermValue, TermValue},
};
use rIC3::{
    Engine, McResult, McWitness,
    frontend::{Frontend, btor::BtorFrontend},
    ic3::{IC3, IC3Config},
    transys::certify::BlWitness,
};
use std::{
    fs::{self},
    mem::take,
    path::Path,
    sync::Arc,
    time::Instant,
};

impl CIll {
    pub fn check_inductive(&mut self) -> anyhow::Result<bool> {
        let ind_start = Instant::now();
        let mut cfg = IC3Config::default();
        cfg.pred_prop = true;
        cfg.preproc.preproc = false;
        cfg.time_limit = Some(60 + 6 * self.ts.bad.len() as u64);
        let hard_limit = ic3_hard_limit(cfg.time_limit.unwrap());
        let model = Arc::new(self.ts.clone());
        let mut workers = Vec::with_capacity(2 * self.ts.bad.len());
        for prop in 0..self.ts.bad.len() {
            for local in [true, false] {
                let mut cfg = cfg.clone();
                cfg.local_proof = local;
                cfg.inn = true;
                cfg.prop = Some(prop);
                let model = Arc::clone(&model);
                workers.push(Worker::spawn(
                    WorkerId::Ic3 { prop, local },
                    Some(hard_limit),
                    move |control| {
                        let mut ic3 = IC3::new(cfg, (*model).clone(), VarSymbols::default());
                        control.register_stop(ic3.get_stop_ctrl());
                        if control.is_ignored() {
                            return (false, Vec::new());
                        }
                        control.set_stage(WorkerStage::Checking);
                        let res = ic3.check();
                        control.set_stage(WorkerStage::Invariants);
                        let inv = if control.is_ignored() {
                            Vec::new()
                        } else {
                            ic3.invariant()
                        };
                        control.set_stage(WorkerStage::Cleanup);
                        drop(ic3);
                        (matches!(res, McResult::Safe), inv)
                    },
                )?);
            }
        }
        drop(model);
        let mut invariants = LitVvec::new();
        let mut results = vec![false; self.ts.bad.len()];
        let summary = supervise("IC3", workers, |index, (proved, inv)| {
            // Launch order is property-major, with both modes adjacent. The
            // collector runs only on this thread; completion order is irrelevant.
            results[index / 2] |= proved;
            invariants.extend(inv);
        })?;
        let ic3_proved: Vec<_> = results
            .iter()
            .enumerate()
            .filter_map(|(id, proved)| proved.then_some(id))
            .collect();
        if !ic3_proved.is_empty() {
            info!("IC3 proved {:?} prop.", ic3_proved);
        }
        invariants.subsume_simplify();
        self.rp.save_serde_obj(&invariants, "cill/inv.ron")?;
        release_unused_memory(summary.ignored);
        let remaining: Vec<_> = results
            .iter()
            .enumerate()
            .filter_map(|(id, proved)| (!*proved).then_some(id))
            .collect();
        info!(
            "3-induction: {} properties remain unproved by IC3.",
            remaining.len()
        );
        if !remaining.is_empty() {
            let prepared = Arc::new(CIllKindPreparation::new(
                self.ts.clone(),
                Arc::new(invariants),
            ));
            let mut workers = Vec::with_capacity(remaining.len());
            for prop in remaining {
                let prepared = Arc::clone(&prepared);
                workers.push(Worker::spawn(
                    WorkerId::Induction(prop),
                    None,
                    move |control| {
                        let mut kind = CIllKind::from_prepared(prop, prepared, None);
                        control.set_stage(WorkerStage::Checking);
                        let proved = kind.check().is_safe();
                        control.set_stage(WorkerStage::Cleanup);
                        drop(kind);
                        (prop, proved)
                    },
                )?);
            }
            drop(prepared);
            supervise("3-induction", workers, |_, (prop, proved)| {
                results[prop] = proved
            })?;
        }
        self.res = results;
        let res = self.res.iter().all(|l| *l);

        let mut stat = CIllStat::load(&self.rp)?;
        stat.ind_time += TimeDelta::from_std(ind_start.elapsed())?;
        stat.save(&self.rp)?;

        Ok(res)
    }

    pub fn check_cti(&mut self) -> anyhow::Result<bool> {
        let cti_file = self.rp.path("cill/cti");
        let cti = fs::read_to_string(&cti_file)?;
        let cti = self.btorfe.deserialize_wl_unsafe_certificate(cti);
        let cti = self.bb_map.bitblast_witness(&cti);
        let cti = self.ts_rst.forward_witness(&cti);
        let invariants = Arc::new(self.rp.load_serde_obj("cill/inv.ron")?);
        let mut kind = CIllKind::new(cti.bad_id, self.ts.clone(), invariants, Some(cti));
        if kind.check().is_safe() {
            return Ok(true);
        }
        self.rp.clear_cti()?;
        let witness = kind.witness().into_bl().unwrap();
        self.save_witness(
            &witness,
            self.rp.path("cill/cti"),
            Some(self.rp.path("cill/cti.vcd")),
        )?;
        Ok(false)
    }

    pub fn get_cti(&mut self, id: usize) -> anyhow::Result<BlWitness> {
        let invariants = Arc::new(self.rp.load_serde_obj("cill/inv.ron")?);
        let mut kind = CIllKind::new(id, self.ts.clone(), invariants, None);
        assert!(kind.check().is_unknown());
        let wit = kind.witness().into_bl().unwrap();
        Ok(wit)
    }
}

impl Ric3Proj {
    pub fn refresh_cti(&self, dut_old: &Path, dut_new: &Path) -> anyhow::Result<()> {
        let prop = match self.get_cill_state()? {
            CIllState::Check => {
                self.clear_cti()?;
                return Ok(());
            }
            CIllState::Block(prop) => {
                assert!(self.path("cill/cti").exists());
                prop
            }
        };
        let btor_old = Btor::from_file(dut_old.join("dut.btor"));
        let btorfe_old = BtorFrontend::new(btor_old.clone());
        let mut cti = btorfe_old
            .deserialize_wl_unsafe_certificate(fs::read_to_string(self.path("cill/cti"))?);
        let ywbc_old = fs::read_to_string(dut_old.join("dut.ywb"))?;
        let ywb_old = btor_old.ywb(&ywbc_old);
        let wb_old = btor_old.witness_map(&ywbc_old);
        let wb_old: GHashMap<_, _> = wb_old
            .into_iter()
            .filter(|(_, v)| v[0].path[0] != "\\_witness_")
            .map(|(k, v)| (v, k))
            .collect();

        let btor_new = Btor::from_file(dut_new.join("dut.btor"));
        let mut btorfe_new = BtorFrontend::new(btor_new.clone());
        let ywbc_new = fs::read_to_string(dut_new.join("dut.ywb"))?;
        let ywb_new = btor_new.ywb(&ywbc_new);
        let wb_new = btor_new.witness_map(&ywbc_new);

        let Some(bad_id) = ywb_new
            .asserts
            .iter()
            .position(|s| s.eq(&ywb_old.asserts[cti.bad_id]))
        else {
            info!("{prop} not found. CTI has been removed.");
            self.clear_cti()?;
            self.set_cill_state(CIllState::Check)?;
            return Ok(());
        };
        cti.bad_id = bad_id;

        let mut term_map = GHashMap::new();
        for (n, s) in wb_new {
            if let Some(o) = wb_old.get(&s) {
                term_map.insert(o, n);
            }
        }
        for k in 0..cti.len() {
            for x in take(&mut cti.input[k]) {
                if let Some(n) = term_map.get(x.t()) {
                    cti.input[k].push(BvTermValue::new(n.clone(), x.v().clone()));
                }
            }
            for x in take(&mut cti.state[k]) {
                if let Some(n) = term_map.get(x.t()) {
                    let x = x.into_bv();
                    cti.state[k].push(TermValue::new(n.clone(), fol::Value::Bv(x.v().clone())));
                }
            }
        }
        fs::write(
            self.path("cill/cti"),
            format!("{}", btorfe_new.unsafe_certificate(McWitness::Wl(cti))),
        )?;
        Ok(())
    }
}
