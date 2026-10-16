use crate::cli::{
    cache::Ric3Proj,
    cill::{
        CIll, CIllPhase,
        kind::{CIllKind, CIllKindPreparation},
        utils::CIllStat,
        worker::{Worker, WorkerId, WorkerStage, WorkerSummary, supervise},
    },
};
use btor::Btor;
use chrono::TimeDelta;
use giputils::hash::GHashMap;
use log::info;
use logicrs::{
    LitVec, LitVvec, VarSymbols,
    fol::{self, BvTermValue, TermValue},
};
use rIC3::{
    Engine, McResult, McWitness,
    frontend::{Frontend, btor::BtorFrontend},
    ic3::{IC3, IC3Config},
    transys::certify::BlWitness,
};
use std::{
    fs::{self}, mem::take, path::Path, sync::{Arc, Mutex}, time::{Duration, Instant},
};

type Ic3Output = (bool, Vec<LitVec>);
type SnapshotSlot = Arc<Mutex<Ic3Snapshot>>;

#[derive(Default)]
struct Ic3Snapshot {
    closed: bool,
    output: Option<(Instant, Ic3Output)>,
}

impl Ic3Snapshot {
    fn publish(&mut self, output: Ic3Output) -> bool {
        if self.closed {
            return false;
        }
        self.output = Some((Instant::now(), output));
        true
    }

    fn close(&mut self, deadline: Option<Instant>) -> Option<Ic3Output> {
        self.closed = true;
        self.output.take().and_then(|(published, output)| {
            deadline
                .is_none_or(|deadline| published <= deadline)
                .then_some(output)
        })
    }
}

fn collect_ic3_results(
    workers: Vec<Worker<Ic3Output>>,
    snapshots: Vec<(Option<Instant>, SnapshotSlot)>,
    results: &mut [bool],
    invariants: &mut LitVvec,
) -> anyhow::Result<WorkerSummary> {
    let summary = supervise("IC3", workers, |index, (proved, inv)| {
        // Full outputs already include the established invariant. Drop the
        // fallback rather than collecting it twice.
        let fallback = snapshots[index].1.lock().unwrap().close(None);
        drop(fallback);
        results[index / 2] |= proved;
        invariants.extend(inv);
    })?;
    let mut recovered = 0;
    for (index, (deadline, snapshot)) in snapshots.into_iter().enumerate() {
        let fallback = snapshot.lock().unwrap().close(deadline);
        if let Some((proved, inv)) = fallback {
            results[index / 2] |= proved;
            invariants.extend(inv);
            recovered += 1;
        }
    }
    if recovered != 0 {
        info!("IC3: retained established results from {recovered} ignored workers.");
    }
    Ok(summary)
}

impl CIll {
    pub fn check_inductive(&mut self) -> anyhow::Result<bool> {
        let ind_start = Instant::now();
        let mut cfg = IC3Config::default();
        let t = 60 + 6 * self.ts.bad.len() as u64;
        cfg.pred_prop = true;
        cfg.preproc.preproc = false;
        cfg.time_limit = Some(t);
        let model = Arc::new(self.ts.clone());
        let mut workers = Vec::with_capacity(2 * self.ts.bad.len());
        let mut snapshots = Vec::with_capacity(2 * self.ts.bad.len());
        for prop in 0..self.ts.bad.len() {
            for local in [true, false] {
                let mut cfg = cfg.clone();
                cfg.local_proof = local;
                cfg.inn = true;
                cfg.prop = Some(prop);
                let model = Arc::clone(&model);
                let snapshot = Arc::new(Mutex::new(Ic3Snapshot::default()));
                let worker_snapshot = Arc::clone(&snapshot);
                let worker = Worker::spawn(
                    WorkerId::Ic3 { prop, local },
                    Some(Duration::from_secs(t + (t >> 1))),
                    move |control| {
                        let mut ic3 = IC3::new(cfg, (*model).clone(), VarSymbols::default());
                        control.register_stop(ic3.get_stop_ctrl());
                        if control.is_ignored() {
                            return (false, Vec::new());
                        }
                        control.set_stage(WorkerStage::Checking);
                        let res = ic3.check();
                        let proved = matches!(res, McResult::Safe);
                        control.set_stage(WorkerStage::Invariants);
                        let inv = if control.is_ignored() {
                            Vec::new()
                        } else {
                            // Publish only already-established cubes, before
                            // the additional SAT search can become a straggler.
                            let established = ic3.established_invariant();
                            let published = worker_snapshot
                                .lock()
                                .unwrap()
                                .publish((proved, established));
                            if published && !control.is_ignored() {
                                ic3.invariant()
                            } else {
                                Vec::new()
                            }
                        };
                        control.set_stage(WorkerStage::Cleanup);
                        drop(ic3);
                        (proved, inv)
                    },
                )?;
                snapshots.push((worker.deadline(), snapshot));
                workers.push(worker);
            }
        }
        drop(model);

        let mut invariants = LitVvec::new();
        let mut results = vec![false; self.ts.bad.len()];
        // Launch order is property-major, with both modes adjacent. Both full
        // outputs and fallbacks are collected only on this thread.
        let _ = collect_ic3_results(workers, snapshots, &mut results, &mut invariants)?;
        let ic3_proved: Vec<_> = results
            .iter()
            .enumerate()
            .filter_map(|(id, proved)| proved.then_some(id))
            .collect();
        info!("IC3 proved {:?} prop.", ic3_proved);
        invariants.subsume_simplify();
        self.rp.save_serde_obj(&invariants, "cill/inv.ron")?;
        let remaining: Vec<_> = results
            .iter()
            .enumerate()
            .filter_map(|(id, proved)| (!*proved).then_some(id))
            .collect();
        info!(
            "{}-induction: {} properties remain unproved by IC3.",
            self.ind_depth,
            remaining.len()
        );

        let prepared = Arc::new(CIllKindPreparation::new(
            self.ts.clone(),
            Arc::new(invariants),
            self.ind_depth,
        ));
        let mut results = vec![true; self.ts.bad.len()];
        let mut workers = Vec::with_capacity(remaining.len());
        for prop in remaining {
            let prepared = Arc::clone(&prepared);
            workers.push(Worker::spawn(
                WorkerId::Induction(prop),
                Some(Duration::from_secs(t)),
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
        supervise(
            &format!("{}-induction", self.ind_depth),
            workers,
            |_, (prop, proved)| results[prop] = proved,
        )?;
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
        let mut kind = CIllKind::new(
            cti.bad_id,
            self.ts.clone(),
            invariants,
            Some(cti),
            self.ind_depth,
        );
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
        let mut kind = CIllKind::new(id, self.ts.clone(), invariants, None, self.ind_depth);
        assert!(kind.check().is_unknown());
        let wit = kind.witness().into_bl().unwrap();
        Ok(wit)
    }
}

impl Ric3Proj {
    pub fn refresh_cti(&self, dut_old: &Path, dut_new: &Path) -> anyhow::Result<()> {
        let mut state = self.get_cill_state()?;
        let prop = match &state.phase {
            CIllPhase::Check => {
                self.clear_cti()?;
                return Ok(());
            }
            CIllPhase::Block(prop) => {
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
            state.phase = CIllPhase::Check;
            self.set_cill_state(state)?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use logicrs::Var;
    use std::{sync::mpsc, time::Duration};

    fn output(proved: bool, vars: &[usize]) -> Ic3Output {
        (
            proved,
            vars.iter()
                .map(|&var| LitVec::from(Var::new(var).lit()))
                .collect(),
        )
    }

    #[test]
    fn snapshot_accepts_deadline_boundary_but_rejects_late_publication() {
        let deadline = Instant::now();
        let mut on_time = Ic3Snapshot {
            closed: false,
            output: Some((deadline, output(true, &[1]))),
        };
        assert_eq!(on_time.close(Some(deadline)), Some(output(true, &[1])));
        assert!(!on_time.publish(output(true, &[2])));
        assert!(on_time.close(None).is_none());

        let mut late = Ic3Snapshot {
            closed: false,
            output: Some((deadline + Duration::from_nanos(1), output(true, &[2]))),
        };
        assert!(late.close(Some(deadline)).is_none());
        assert!(!late.publish(output(true, &[3])));

        let mut pending = Ic3Snapshot::default();
        assert!(pending.close(Some(deadline)).is_none());
        assert!(!pending.publish(output(true, &[4])));
    }

    #[test]
    fn accepted_full_output_replaces_its_fallback_without_duplicates() {
        let snapshot = Arc::new(Mutex::new(Ic3Snapshot::default()));
        let published = Arc::clone(&snapshot);
        let worker = Worker::spawn(
            WorkerId::Ic3 {
                prop: 0,
                local: true,
            },
            None,
            move |_| {
                assert!(published.lock().unwrap().publish(output(false, &[1])));
                output(true, &[1, 2])
            },
        )
        .unwrap();
        let mut results = [false];
        let mut invariants = LitVvec::new();
        let summary = collect_ic3_results(
            vec![worker],
            vec![(None, Arc::clone(&snapshot))],
            &mut results,
            &mut invariants,
        )
        .unwrap();
        assert_eq!(summary.finished, 1);
        assert_eq!(summary.ignored, 0);
        assert_eq!(results, [true]);
        assert_eq!(
            Vec::from_iter(invariants.iter().cloned()),
            output(true, &[1, 2]).1
        );
        assert!(snapshot.lock().unwrap().closed);
        assert!(snapshot.lock().unwrap().close(None).is_none());
    }

    #[test]
    fn extraction_straggler_preserves_snapshot_but_check_straggler_has_none() {
        let mut workers = Vec::new();
        let mut snapshots = Vec::new();
        let mut releases = Vec::new();
        let mut exits = Vec::new();
        for local in [true, false] {
            let snapshot = Arc::new(Mutex::new(Ic3Snapshot::default()));
            let published = Arc::clone(&snapshot);
            let (ready_tx, ready_rx) = mpsc::channel();
            let (release_tx, release_rx) = mpsc::channel();
            let (exit_tx, exit_rx) = mpsc::channel();
            let worker = Worker::spawn(
                WorkerId::Ic3 { prop: 0, local },
                Some(Duration::from_secs(2)),
                move |control| {
                    if local {
                        assert!(published.lock().unwrap().publish(output(true, &[1])));
                        control.set_stage(WorkerStage::Invariants);
                    } else {
                        control.set_stage(WorkerStage::Checking);
                    }
                    ready_tx.send(()).unwrap();
                    release_rx.recv().unwrap();
                    // After the phase closes, neither the stuck check nor a
                    // returning extractor may publish a late snapshot/result.
                    assert!(!published.lock().unwrap().publish(output(true, &[99])));
                    exit_tx.send(()).unwrap();
                    output(true, &[1, 99])
                },
            )
            .unwrap();
            ready_rx.recv_timeout(Duration::from_secs(5)).unwrap();
            snapshots.push((worker.deadline(), snapshot));
            workers.push(worker);
            releases.push(release_tx);
            exits.push(exit_rx);
        }
        let mut results = [false];
        let mut invariants = LitVvec::new();
        let summary =
            collect_ic3_results(workers, snapshots, &mut results, &mut invariants).unwrap();
        for release in releases {
            release.send(()).unwrap();
        }
        for exit in exits {
            exit.recv_timeout(Duration::from_secs(5)).unwrap();
        }
        assert_eq!(summary.finished, 0);
        assert_eq!(summary.ignored, 2);
        assert_eq!(results, [true]);
        assert_eq!(
            Vec::from_iter(invariants.iter().cloned()),
            output(true, &[1]).1
        );
    }
}
