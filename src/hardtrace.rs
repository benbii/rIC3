use crate::{
    Lit, LitVec, Var,
    gipsat::DagCnfSolver,
    kissat::Kissat,
    transys::{
        Transys,
        certify::{BlWitness, Restore},
        nodep::NoDepTransysUnroll,
    },
};
use clap::Args;
use log::warn;
use std::{fs, path::PathBuf, sync::Arc};

#[derive(Args, Clone, Debug)]
pub struct HardTraceConfig {
    /// Induction depth
    #[arg(long, default_value_t = 3)]
    pub depth: usize,
    /// IC3 invariant dump; repeat for every completed worker
    #[arg(long, required = true)]
    pub invariant: Vec<PathBuf>,
}

/// Run one fixed-depth, simple-path induction query and return its hard trace.
/// X in both CTI (hard traces) and CEX (counterexamples) means “value left out—it isn’t needed to
/// explain this failure”; it is NOT a hardware unknown.
pub fn hard_trace(cfg: HardTraceConfig, mut ts: Transys, rst: Restore) -> Option<BlWitness> {
    let bad_id = rst.prop.expect("hard-trace requires a selected property");
    let init_var = rst.restore_var(rst.init_var());
    let mut invariant = Vec::new();
    for path in cfg.invariant {
        let data = fs::read(path).unwrap();
        let mut offset = 0;
        while offset + 4 <= data.len() {
            let size = u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap());
            let size = size as usize * 4; // u32::MAX * 4 cannot overflow
            offset += 4;
            if offset + size > data.len() {
                break;
            }
            let mut cube = LitVec::new();
            let mut mapped = true;
            for pos in (offset..offset + size).step_by(4) {
                let raw = i32::from_le_bytes(data[pos..pos + 4].try_into().unwrap());
                let var = raw.checked_abs().map(|v| Var(v as u32)).unwrap();
                if var.is_constant() {
                    warn!("True or false in invariant clause WTF?");
                    mapped = false;
                    continue;
                }
                // IC3 may activate the reserved initialization-phase latch. A hard trace is an
                // induction-step trace, so specialize its dumped clauses to the steady phase
                // (init_var = false) without adding the hidden latch to this transition system.
                if var == init_var {
                    // The dumped cube literal +init_var becomes the true clause literal -init_var,
                    // making the clause vacuous. Else init_var never satisfies the clause.
                    if raw > 0 {
                        mapped = false;
                    }
                    continue;
                }
                let lit = Lit::new(var, raw > 0);
                if let Some(lit) = rst.try_forward(lit) {
                    cube.push(lit);
                } else {
                    mapped = false;
                }
            }
            offset += size;
            if mapped {
                invariant.push(cube);
            }
        }
    }

    let invar_ands = (!invariant.is_empty()).then(|| {
        let mut clauses = LitVec::new();
        for cube in &invariant {
            clauses.push(ts.rel_mut().new_or(!cube));
        }
        ts.rel_mut().new_and(clauses)
    });
    let lift_rel = Arc::clone(&ts.rel);
    let mut uts = NoDepTransysUnroll::new(ts.remove_dep());
    uts.unroll_to(cfg.depth);
    let mut simple_path = Vec::new();
    let latches = uts.ts.latch.clone();
    for j in 1..=cfg.depth {
        for i in 0..j {
            let mut different = LitVec::new();
            for &latch in &latches {
                let li = uts.lit_next(latch.lit(), i);
                let lj = uts.lit_next(latch.lit(), j);
                let xor = uts.new_var().lit();
                simple_path.push(LitVec::from([!li, lj, xor]));
                simple_path.push(LitVec::from([li, !lj, xor]));
                simple_path.push(LitVec::from([li, lj, !xor]));
                simple_path.push(LitVec::from([!li, !lj, !xor]));
                different.push(xor);
            }
            simple_path.push(different);
        }
    }

    let mut solver = Kissat::new();
    solver.new_var_to(uts.max_var);
    for frame in 0..=cfg.depth {
        uts.load_trans_k(&mut solver, frame, true);
        if frame == cfg.depth {
            continue;
        }
        for bad in uts.lits_next(&uts.ts.bad, frame) {
            solver.add_clause(&[!bad]);
        }
        for cube in &invariant {
            let clause: LitVec = uts.lits_next(cube, frame).map(|l| !l).collect();
            solver.add_clause(&clause);
        }
    }
    for clause in simple_path {
        solver.add_clause(&clause);
    }
    solver.add_clause(&[uts.lit_next(uts.ts.bad[0], cfg.depth)]);
    if !solver.ksat_solve(&[]) {
        return None;
    }
    let mut witness = uts.witness_k(&solver);

    // Keep a concrete separating latch for each pair. Unlike merely assuming
    // simple path in the lift solver, this makes the displayed cubes disjoint
    // even when omitted latch bits are filled independently.
    let mut separate = vec![LitVec::new(); witness.len()];
    for j in 1..witness.len() {
        for i in 0..j {
            let (li, lj) = latches
                .iter()
                .find_map(|latch| {
                    let vi = solver.ksat_satval(uts.lit_next(latch.lit(), i))?;
                    let vj = solver.ksat_satval(uts.lit_next(latch.lit(), j))?;
                    (vi != vj).then_some((Lit::new(*latch, vi), Lit::new(*latch, vj)))
                })
                .expect("simple-path model contains equal states");
            separate[i].push(li);
            separate[j].push(lj);
        }
    }
    drop(solver);

    // Keep inputs, shrink latch cubes backwards while preserving constraints,
    // prefix assumptions, the next retained cube and simple-path separators.
    let mut lift = DagCnfSolver::new(lift_rel);
    let mut target = LitVec::from(uts.ts.bad[0]);
    for frame in (0..witness.len()).rev() {
        let mut assump = LitVec::from(Lit::default());
        assump.extend_from_slice(&witness.input[frame]);
        assump.extend_from_slice(&witness.state[frame]);
        target.extend_from_slice(&separate[frame]);
        target.extend_from_slice(&uts.ts.constraint);
        if frame < cfg.depth {
            target.extend(uts.ts.bad.iter().map(|l| !*l));
            target.extend(invar_ands);
        }
        let mut cst = !target;
        cst.sort();
        cst.dedup();
        cst.push(Lit::default()); // Temporary-constraint activation slot.
        let a = lift.dcs_solve(&mut assump, &mut [&mut cst], &[], u32::MAX);
        assert!(!a.unwrap(), "cannot reach in 1 step?");
        witness.state[frame].retain(|l| lift.unsat_has(*l) || separate[frame].contains(l));
        target = witness.state[frame].map(|l| uts.ts.next(l));
    }
    witness.bad_id = bad_id;
    Some(rst.restore_witness(&witness))
}
