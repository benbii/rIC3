mod worker;

use super::vcd::wlwitness_vcd;
use crate::logger_init;
use anyhow::{Context, Result, ensure};
use btor::Btor;
use giputils::file::remove_if_exists;
use logicrs::{Lit, LitVec, LitVvec, VarSymbols, fol::Sort, satif::Satif};
use rIC3::{
    Engine, McResult,
    bmc::{BMC, BMCConfig},
    frontend::{Frontend, btor::BtorFrontend},
    ic3::{IC3, IC3Config},
    transys::{
        Transys, TransysIf,
        certify::{BlWitness, Restore},
        unroll::TransysUnroll,
    },
    wltransys::{bitblast::BitblastMap, symbol::WlTsSymbol},
};
use rayon::prelude::*;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::{
    collections::HashMap,
    env, fs,
    io::{BufWriter, Write},
    ops::ControlFlow,
    path::{Path, PathBuf},
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};
use worker::{Worker, WorkerId, WorkerStage, supervise};

const OUTPUT: &str = "ric3proj/local-proof";

pub(super) fn run(path: &Path, depth: usize) -> Result<()> {
    if env::var_os("RUST_LOG").is_none() {
        unsafe { env::set_var("RUST_LOG", "info,rIC3=warn,giputils::logger=warn") };
    }
    logger_init(env_logger::Target::Stderr);
    let path = path.canonicalize()?;
    let hash = digest(&path)?;
    let btor = Btor::from_file(&path);
    ensure!(digest(&path)? == hash, "model changed while reading");
    ensure!(!btor.bad.is_empty(), "BTOR2 contains no assertions");

    let output = Path::new(OUTPUT);
    fs::create_dir_all(output)?;
    let absolute_output = output.canonicalize()?;
    let artifacts = ["proof.json", "cex.vcd", "cti"];
    for artifact in artifacts {
        ensure!(
            !path.starts_with(absolute_output.join(artifact)),
            "model overlaps local-proof outputs"
        );
    }
    for artifact in artifacts {
        remove_if_exists(output.join(artifact))?;
    }
    let model = Model::new(btor);
    let base_complete = match bmc(&model.ts, depth)? {
        Search::Cex(trace) => return model.write_cex(output, &hash, depth, &trace),
        Search::Done(base_complete) => base_complete,
    };
    let time = 60 + 6 * model.ts.bad.len() as u64;
    let (ic3, shared) = match ic3(&model.ts, time)? {
        Search::Cex(trace) => return model.write_cex(output, &hash, depth, &trace),
        Search::Done(candidates) => candidates,
    };
    let pending: Vec<_> = ic3
        .iter()
        .enumerate()
        .filter_map(|(id, entry)| entry.is_none().then_some(id))
        .collect();
    let shared = Arc::new(shared);
    let steps = induction(&model.ts, &pending, Arc::clone(&shared), depth, time)?;
    let results = Results::collect(pending, steps, base_complete);
    let ic3: Vec<_> = ic3.into_iter().flatten().collect();
    model.write_results(output, &hash, depth, &shared, &ic3, &results)
}

enum Search<T> {
    Cex(BlWitness),
    Done(T),
}

fn bmc(ts: &Transys, depth: usize) -> Result<Search<bool>> {
    let mut workers = Vec::new();
    let ts = Arc::new(ts.clone());
    for (index, stride) in [0, 1, 3, 5, 10, 15].into_iter().enumerate() {
        let mut cfg = BMCConfig::default();
        cfg.preproc.scorr = false;
        cfg.preproc.frts = false;
        if stride == 0 {
            // This worker checks every base frame without skipping timed-out SAT calls.
            cfg.end = depth - 1;
        } else {
            cfg.step = stride;
            cfg.time_limit = Some(15);
        }
        let ts = Arc::clone(&ts);
        workers.push(Worker::spawn(
            WorkerId::Bmc(index),
            Some(Duration::from_secs(30)),
            move |control| {
                let mut engine = BMC::new(cfg, (*ts).clone());
                control.set_stage(WorkerStage::Checking);
                let result = match engine.check() {
                    McResult::Unsafe(_) => Search::Cex(engine.witness().into_bl().unwrap()),
                    result => Search::Done(
                        stride == 0
                            && matches!(result, McResult::Unknown(Some(k)) if k == depth - 1),
                    ),
                };
                control.set_stage(WorkerStage::Cleanup);
                result
            },
        )?);
    }
    let mut result = Search::Done(false);
    supervise("BMC", workers, |_, next| match next {
        Search::Cex(_) => {
            result = next;
            ControlFlow::Break(())
        }
        Search::Done(true) => {
            result = next;
            ControlFlow::Continue(())
        }
        Search::Done(false) => ControlFlow::Continue(()),
    })?;
    Ok(result)
}

type Ic3Output = (bool, Vec<LitVec>);

#[derive(Default)]
struct Ic3Snapshot(Mutex<Option<(Instant, Ic3Output)>>);

impl Ic3Snapshot {
    fn recover(&self, deadline: Option<Instant>) -> Option<Ic3Output> {
        let (finished, output) = self.0.lock().unwrap().take()?;
        deadline
            .is_none_or(|deadline| finished <= deadline)
            .then_some(output)
    }
}

fn ic3(ts: &Transys, time: u64) -> Result<Search<(Vec<Option<Ic3Candidate>>, LitVvec)>> {
    let mut workers = Vec::new();
    let mut snapshots = Vec::new();
    let ts = Arc::new(ts.clone());
    for prop in 0..ts.bad.len() {
        for local in [true, false] {
            let mut cfg = IC3Config::default();
            cfg.pred_prop = true;
            cfg.preproc.preproc = false;
            cfg.time_limit = Some(time);
            cfg.local_proof = local;
            cfg.inn = true;
            cfg.prop = Some(prop);
            let ts = Arc::clone(&ts);
            let snapshot = Arc::new(Ic3Snapshot::default());
            let save = Arc::clone(&snapshot);
            let worker = Worker::spawn(
                WorkerId::Ic3 { prop, local },
                Some(Duration::from_secs(time + (time >> 1))),
                move |control| {
                    let mut engine = IC3::new(cfg, (*ts).clone(), VarSymbols::default());
                    control.register_stop(engine.get_stop_ctrl());
                    if control.is_ignored() {
                        return Search::Done((false, Vec::new()));
                    }
                    control.set_stage(WorkerStage::Checking);
                    let result = engine.check();
                    if result.is_unsafe() {
                        return Search::Cex(engine.witness().into_bl().unwrap());
                    }
                    let proved = result.is_safe();
                    control.set_stage(WorkerStage::Invariants);
                    if control.is_ignored() {
                        return Search::Done((false, Vec::new()));
                    }
                    // Keep the fixed-point/infinity frames if further extraction runs over budget.
                    let established = engine.established_invariant();
                    *save.0.lock().unwrap() = Some((Instant::now(), (proved, established)));
                    let cubes = if control.is_ignored() {
                        Vec::new()
                    } else {
                        engine.invariant()
                    };
                    control.set_stage(WorkerStage::Cleanup);
                    Search::Done((proved, cubes))
                },
            )?;
            snapshots.push((worker.deadline(), snapshot));
            workers.push(worker);
        }
    }
    let mut completed: Vec<_> = (0..workers.len()).map(|_| None).collect();
    let mut cex = None;
    supervise("IC3", workers, |index, result| match result {
        Search::Cex(trace) => {
            cex = Some(trace);
            ControlFlow::Break(())
        }
        Search::Done(output) => {
            snapshots[index].1.recover(None);
            completed[index] = Some(output);
            ControlFlow::Continue(())
        }
    })?;
    if let Some(trace) = cex {
        return Ok(Search::Cex(trace));
    }
    let mut candidates: Vec<Option<Ic3Candidate>> = (0..ts.bad.len()).map(|_| None).collect();
    let mut shared = LitVvec::new();
    for (index, (output, (deadline, snapshot))) in completed.into_iter().zip(snapshots).enumerate()
    {
        if let Some((proved, cubes)) = output.or_else(|| snapshot.recover(deadline)) {
            let target = index / 2;
            if proved
                && candidates[target]
                    .as_ref()
                    .is_none_or(|old| cubes.len() < old.cubes.len())
            {
                candidates[target] = Some(Ic3Candidate {
                    target,
                    local: index.is_multiple_of(2),
                    cubes: cubes.iter().map(|cube| clause(cube)).collect(),
                });
            }
            shared.extend(cubes);
        }
    }
    shared.subsume_simplify();
    Ok(Search::Done((candidates, shared)))
}

enum Step {
    Unsat(KindCore),
    Sat(BlWitness),
}

fn induct(uts: &TransysUnroll<Transys>, shared: &LitVvec, target: usize) -> Option<Step> {
    let depth = uts.num_unroll;
    let mut solver = cadical::CaDiCaL::new();
    solver.new_var_to(uts.max_var);
    let assertions: Vec<_> = (0..uts.ts.bad.len())
        .map(|_| solver.new_var().lit())
        .collect();
    let cubes: Vec<_> = (0..shared.len()).map(|_| solver.new_var().lit()).collect();
    for frame in 0..=depth {
        uts.load_trans(&mut solver, frame, true);
        if frame == depth {
            break;
        }
        for (bad, selector) in uts.lits_next(&uts.ts.bad, frame).zip(&assertions) {
            solver.add_clause(&[!*selector, !bad]);
        }
        for (cube, selector) in shared.iter().zip(&cubes) {
            let mut premise: LitVec = uts.lits_next(cube, frame).map(|lit| !lit).collect();
            premise.push(!*selector);
            solver.add_clause(&premise);
        }
    }
    let bad = uts.lit_next(uts.ts.bad[target], depth);
    let assumptions: LitVec = std::iter::once(bad)
        .chain(assertions.iter().chain(&cubes).copied())
        .collect();
    if solver.try_solve(&assumptions, Vec::new())? {
        let mut witness = uts.witness(&solver);
        witness.bad_id = target;
        Some(Step::Sat(witness))
    } else {
        let failed = |selectors: &[Lit]| {
            selectors
                .iter()
                .enumerate()
                .filter_map(|(id, lit)| solver.unsat_has(*lit).then_some(id))
                .collect()
        };
        Some(Step::Unsat(KindCore {
            assertions: failed(&assertions),
            shared_cubes: failed(&cubes),
        }))
    }
}

fn induction(
    ts: &Transys,
    pending: &[usize],
    shared: Arc<LitVvec>,
    depth: usize,
    time: u64,
) -> Result<Vec<Option<Step>>> {
    if pending.is_empty() {
        return Ok(Vec::new());
    }
    let mut uts = TransysUnroll::new(ts);
    uts.enable_simple_path();
    uts.unroll_to(depth);
    let uts = Arc::new(uts);
    let mut workers = Vec::new();
    for &target in pending {
        let uts = Arc::clone(&uts);
        let shared = Arc::clone(&shared);
        workers.push(Worker::spawn(
            WorkerId::Induction(target),
            Some(Duration::from_secs(time)),
            move |control| {
                control.set_stage(WorkerStage::Checking);
                induct(&uts, &shared, target)
            },
        )?);
    }
    let mut steps: Vec<_> = pending.iter().map(|_| None).collect();
    supervise("Induction", workers, |index, step| {
        steps[index] = step;
        ControlFlow::Continue(())
    })?;
    Ok(steps)
}

#[derive(Default)]
struct Results {
    kind: Vec<KindCandidate>,
    unproved: Vec<usize>,
    traces: Vec<BlWitness>,
    base_open: Vec<usize>,
    timed_out: Vec<usize>,
}

impl Results {
    fn collect(pending: Vec<usize>, steps: Vec<Option<Step>>, base_complete: bool) -> Self {
        let mut results = Self::default();
        for (target, step) in pending.into_iter().zip(steps) {
            match step {
                Some(Step::Unsat(core)) => {
                    results.kind.push(KindCandidate { target, core });
                    if base_complete {
                        continue;
                    }
                    results.base_open.push(target);
                }
                Some(Step::Sat(witness)) => results.traces.push(witness),
                None => results.timed_out.push(target),
            }
            results.unproved.push(target);
        }
        results
    }
}

struct Model {
    frontend: BtorFrontend,
    symbols: WlTsSymbol,
    ts: Transys,
    restore: Restore,
    bitblast: BitblastMap,
}

impl Model {
    fn new(btor: Btor) -> Self {
        let mut frontend = BtorFrontend::new(btor);
        let (words, symbols) = frontend.wts();
        let (mut ts, bitblast) = words.bitblast_to_ts();
        let mut restore = Restore::new(&ts);
        ts.simplify(&mut restore);
        ts.remove_gate_init(&mut restore);
        assert!(restore.init_var().is_none());
        Self {
            frontend,
            symbols,
            ts,
            restore,
            bitblast,
        }
    }

    fn write_trace(&self, trace: &BlWitness, path: &Path) -> Result<()> {
        let mut trace = self
            .bitblast
            .restore_witness(&self.restore.restore_witness(trace));
        let observe = self
            .symbols
            .keys()
            .filter(|term| matches!(term.sort(), Sort::Bv(_)))
            .cloned()
            .collect();
        trace.enrich(&observe);
        let mut file = BufWriter::new(fs::File::create(path)?);
        wlwitness_vcd(&trace, &self.symbols, &mut file)?;
        file.flush()?;
        Ok(())
    }

    fn write_cex(&self, output: &Path, hash: &str, depth: usize, trace: &BlWitness) -> Result<()> {
        let path = output.join("cex.vcd");
        self.write_trace(trace, &path)?;
        let results = Results {
            unproved: (0..self.ts.bad.len()).collect(),
            ..Results::default()
        };
        self.export(output, hash, depth, &LitVvec::new(), &[], &results)?;
        let name = assertion_name(&self.symbols.prop, trace.bad_id);
        println!(
            "CEX {name} at step {} ({})",
            trace.len() - 1,
            path.display()
        );
        Ok(())
    }

    fn write_results(
        &self,
        output: &Path,
        hash: &str,
        depth: usize,
        shared: &LitVvec,
        ic3: &[Ic3Candidate],
        results: &Results,
    ) -> Result<()> {
        let trace_dir = output.join("cti");
        if !results.traces.is_empty() {
            fs::create_dir(&trace_dir)?;
            let paths = trace_paths(&trace_dir, &self.symbols.prop);
            results.traces.par_iter().try_for_each(|trace| {
                let mut trace = trace.clone();
                trace.lift(
                    &self.ts,
                    Some(|frame| {
                        if frame < depth {
                            !&self.ts.bad
                        } else {
                            LitVec::new()
                        }
                    }),
                );
                self.write_trace(&trace, &paths[trace.bad_id])
            })?;
        }
        self.export(output, hash, depth, shared, ic3, results)?;
        if results.unproved.is_empty() {
            println!(
                "PROVED {0}/{0} assertions ({1}/proof.json)",
                self.ts.bad.len(),
                output.display()
            );
        } else {
            println!(
                "OPEN {}/{} assertions, {} CTIs, {} induction timeouts, {} incomplete bases ({})",
                results.unproved.len(),
                self.ts.bad.len(),
                results.traces.len(),
                results.timed_out.len(),
                results.base_open.len(),
                output.display(),
            );
        }
        Ok(())
    }

    fn export(
        &self,
        output: &Path,
        hash: &str,
        depth: usize,
        shared: &LitVvec,
        ic3: &[Ic3Candidate],
        results: &Results,
    ) -> Result<()> {
        let ts = &self.ts;
        let model = BooleanModel {
            variables: ts.max_var().0 + 1,
            inputs: ts.input().map(|v| v.0 + 1).collect(),
            latches: ts
                .latch()
                .map(|v| Latch {
                    var: v.0 + 1,
                    init: ts.init(v).map(|lit| lit.try_constant().unwrap()),
                    next: signed(ts.next(v.lit())),
                })
                .collect(),
            relation: ts.trans().map(|row| clause(row)).collect(),
            constraints: ts.constraint().map(signed).collect(),
            bads: clause(&ts.bad),
        };
        let port_bits = ts
            .input()
            .chain(ts.latch())
            .filter_map(|var| {
                let original = self.restore.try_restore(var.lit())?;
                let (term, bit) = self.bitblast.try_restore(original.var())?;
                let (state, slot) = self.frontend.original_port(&term)?;
                Some(PortBit {
                    var: var.0 + 1,
                    state,
                    slot,
                    bit,
                    inverted: !original.polarity(),
                })
            })
            .collect();
        let export = Export {
            version: 1,
            btor_sha256: hash,
            model,
            port_bits,
            assertion_names: &self.symbols.prop,
            depth,
            simple_path: true,
            shared_cubes: shared.iter().map(|cube| clause(cube)).collect(),
            ic3,
            kind: &results.kind,
            unproved: &results.unproved,
            timed_out: &results.timed_out,
            base_open: &results.base_open,
        };
        let mut tmp = tempfile::NamedTempFile::new_in(output)?;
        let mut writer = BufWriter::new(tmp.as_file_mut());
        serde_json::to_writer(&mut writer, &export)?;
        writer.flush()?;
        drop(writer);
        tmp.persist(output.join("proof.json"))?;
        Ok(())
    }
}

fn digest(path: &Path) -> Result<String> {
    let bytes = fs::read(path).with_context(|| format!("read {}", path.display()))?;
    Ok(format!("{:x}", Sha256::digest(bytes)))
}

fn assertion_name(labels: &[String], index: usize) -> String {
    let label = &labels[index];
    if label.is_empty() {
        format!("@{index}")
    } else {
        label.clone()
    }
}

fn trace_paths(dir: &Path, labels: &[String]) -> Vec<PathBuf> {
    let keys: Vec<_> = labels
        .iter()
        .map(|label| label.to_ascii_lowercase())
        .collect();
    let mut counts = HashMap::new();
    for key in &keys {
        *counts.entry(key).or_insert(0) += 1;
    }
    labels
        .iter()
        .zip(&keys)
        .enumerate()
        .map(|(index, (label, key))| {
            let portable = !label.is_empty()
                && label.len() <= 200
                && !label.starts_with('.')
                && label
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || b"_.-".contains(&byte));
            if portable && counts[key] == 1 {
                dir.join(format!("{label}.vcd"))
            } else {
                dir.join(format!("@{index}.vcd"))
            }
        })
        .collect()
}

// Variables are one-based. Literal 1 is false and literal -1 is true.
fn signed(lit: Lit) -> i64 {
    let var = i64::from(lit.var().0) + 1;
    if lit.polarity() { var } else { -var }
}

fn clause(lits: &[Lit]) -> Vec<i64> {
    lits.iter().copied().map(signed).collect()
}

#[derive(Serialize)]
struct Latch {
    var: u32,
    init: Option<bool>,
    next: i64,
}

#[derive(Serialize)]
struct PortBit {
    var: u32,
    state: bool,
    slot: usize,
    bit: usize,
    inverted: bool,
}

#[derive(Serialize)]
struct BooleanModel {
    variables: u32,
    inputs: Vec<u32>,
    latches: Vec<Latch>,
    relation: Vec<Vec<i64>>,
    constraints: Vec<i64>,
    bads: Vec<i64>,
}

#[derive(Serialize)]
struct Ic3Candidate {
    target: usize,
    local: bool,
    cubes: Vec<Vec<i64>>,
}

#[derive(Serialize)]
struct KindCore {
    assertions: Vec<usize>,
    shared_cubes: Vec<usize>,
}

#[derive(Serialize)]
struct KindCandidate {
    target: usize,
    core: KindCore,
}

#[derive(Serialize)]
struct Export<'a> {
    version: u32,
    btor_sha256: &'a str,
    model: BooleanModel,
    port_bits: Vec<PortBit>,
    assertion_names: &'a [String],
    depth: usize,
    simple_path: bool,
    shared_cubes: Vec<Vec<i64>>,
    ic3: &'a [Ic3Candidate],
    kind: &'a [KindCandidate],
    unproved: &'a [usize],
    #[serde(skip_serializing_if = "<[usize]>::is_empty")]
    timed_out: &'a [usize],
    #[serde(skip_serializing_if = "<[usize]>::is_empty")]
    base_open: &'a [usize],
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

    fn pipeline_model(depth: usize, path: &Path) -> Model {
        let mut text = "1 sort bitvec 1\n2 zero 1\n".to_string();
        let mut node = 3;
        for label in ["first", "second"] {
            let mut previous = 2;
            for stage in 0..=depth {
                writeln!(text, "{node} state 1 {label}.stage{stage}").unwrap();
                writeln!(text, "{} init 1 {node} 2", node + 1).unwrap();
                writeln!(text, "{} next 1 {node} {previous}", node + 2).unwrap();
                previous = node;
                node += 3;
            }
            writeln!(text, "{node} bad {previous} {label}").unwrap();
            node += 1;
        }
        fs::write(path, text).unwrap();
        Model::new(Btor::from_file(path))
    }

    #[test]
    fn writes_a_named_cti_for_each_sat_step_at_the_requested_depth() {
        let dir = tempfile::tempdir().unwrap();
        let depth = 4;
        let model = pipeline_model(depth, &dir.path().join("pipeline.btor2"));
        let shared = Arc::new(LitVvec::new());
        let steps = induction(&model.ts, &[0, 1], Arc::clone(&shared), depth, 5).unwrap();
        let results = Results::collect(vec![0, 1], steps, true);
        assert_eq!(results.unproved, [0, 1]);
        assert_eq!(results.traces.len(), 2);
        model
            .write_results(dir.path(), "", depth, &shared, &[], &results)
            .unwrap();
        for label in ["first", "second"] {
            let path = dir.path().join("cti").join(format!("{label}.vcd"));
            let trace = fs::read_to_string(path).unwrap();
            // Each step has one timestamp, plus a terminal marker for the viewer.
            let times: Vec<_> = trace.lines().filter(|line| line.starts_with('#')).collect();
            assert_eq!(times, ["#0", "#1", "#2", "#3", "#4", "#5"]);
            assert!(trace.contains(&format!("$scope module {label} ")));
        }
    }

    #[test]
    fn leaves_timeouts_and_missing_bases_open_without_ctis() {
        let dir = tempfile::tempdir().unwrap();
        let depth = 3;
        let model = pipeline_model(depth, &dir.path().join("pipeline.btor2"));
        let core = KindCore {
            assertions: vec![0],
            shared_cubes: Vec::new(),
        };
        let results = Results::collect(vec![0, 1], vec![None, Some(Step::Unsat(core))], false);
        model
            .write_results(dir.path(), "", depth, &LitVvec::new(), &[], &results)
            .unwrap();
        let json: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.path().join("proof.json")).unwrap()).unwrap();
        assert_eq!(json["unproved"], serde_json::json!([0, 1]));
        assert_eq!(json["timed_out"], serde_json::json!([0]));
        assert_eq!(json["base_open"], serde_json::json!([1]));
        assert_eq!(json["kind"][0]["target"], 1);
        assert!(!dir.path().join("cti").exists());
    }

    #[test]
    fn names_are_safe_and_unique() {
        let labels = ["ok", "bad/label", "", "dupe", "DUPE", "@1"].map(str::to_owned);
        let paths = trace_paths(Path::new("cti"), &labels);
        let expected =
            ["ok", "@1", "@2", "@3", "@4", "@5"].map(|n| PathBuf::from(format!("cti/{n}.vcd")));
        assert_eq!(paths, expected);
    }

    #[test]
    fn ic3_can_report_a_reachable_cex() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("unsafe.btor2");
        fs::write(&path, "1 sort bitvec 1\n2 zero 1\n3 one 1\n4 state 1 flag\n5 init 1 4 2\n6 next 1 4 3\n7 bad 4 failure\n").unwrap();
        let model = Model::new(Btor::from_file(path));
        let Search::Cex(trace) = ic3(&model.ts, 5).unwrap() else {
            panic!("IC3 lost a reachable counterexample");
        };
        assert_eq!(trace.bad_id, 0);
        assert_eq!(trace.len(), 2);
    }
}
