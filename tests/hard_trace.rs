use rIC3::{
    Engine, Lit, LitVec, McResult, Var,
    cadical::CaDiCaL,
    config::PreprocConfig,
    hardtrace::{HardTraceConfig, hard_trace},
    ic3::{IC3, IC3Config},
    transys::{Transys, certify::Restore, unroll::TransysUnroll},
};
use std::{os::unix::process::ExitStatusExt, process::Command, sync::Arc};

fn counter() -> (Transys, Restore, Var, Var) {
    let mut ts = Transys::new();
    let lo = ts.new_var();
    let hi = ts.new_var();
    let init_var = ts.new_var();
    ts.next.reserve(init_var);
    let next_hi = !ts.rel_mut().new_xnor(lo.lit(), hi.lit());
    let bad = ts.rel_mut().new_and([lo.lit(), hi.lit()]);
    ts.add_latch(lo, Some(Lit::constant(false)), !lo.lit());
    ts.add_latch(hi, Some(Lit::constant(false)), next_hi);
    ts.bad.push(bad);
    let rst = Restore::new(&ts);
    (ts, rst, lo, hi)
}

fn dump_record(lits: &[Lit]) -> Vec<u8> {
    let mut data = Vec::new();
    data.extend(u32::try_from(lits.len()).unwrap().to_le_bytes());
    for lit in lits {
        let var = i32::try_from(lit.var().0).unwrap();
        let raw = if lit.polarity() { var } else { -var };
        data.extend(raw.to_le_bytes());
    }
    data
}

#[test]
fn multiple_dumps_ignore_unmappable_cubes_and_incomplete_tails() {
    let (ts, rst, lo, hi) = counter();
    let dir = tempfile::tempdir().unwrap();
    let partial = dir.path().join("partial.inv");
    let blocking = dir.path().join("blocking.inv");
    let endpoint = dir.path().join("endpoint.inv");

    // This whole cube must be discarded, not shortened to the blocking
    // prefix. The following record is incomplete and must also be ignored.
    let mut data = dump_record(&[lo.lit(), !hi.lit(), Var(999).lit()]);
    data.extend(2_u32.to_le_bytes());
    data.extend(i32::try_from(lo.0).unwrap().to_le_bytes());
    std::fs::write(&partial, data).unwrap();
    std::fs::write(&blocking, dump_record(&[lo.lit(), !hi.lit()])).unwrap();
    std::fs::write(&endpoint, dump_record(&[lo.lit(), hi.lit()])).unwrap();

    let cfg = HardTraceConfig {
        depth: 3,
        invariant: vec![partial.clone()],
    };
    let witness = hard_trace(cfg, ts.clone_deep(), rst.clone()).unwrap();
    assert_eq!(witness.len(), 4);
    assert_eq!(witness.bad_id, 0);

    // Imported invariants are induction hypotheses on the prefix. They must
    // not be assumed at the endpoint that is supposed to violate the target.
    let cfg = HardTraceConfig {
        depth: 3,
        invariant: vec![endpoint],
    };
    assert!(hard_trace(cfg, ts.clone_deep(), rst.clone()).is_some());

    let cfg = HardTraceConfig {
        depth: 3,
        invariant: vec![partial, blocking],
    };
    assert!(hard_trace(cfg, ts, rst).is_none());
}

#[test]
fn cached_restore_expands_signed_alias_chains_and_constants() {
    let mut ts = Transys::new();
    let root = ts.new_var();
    let inverted = ts.new_var();
    let twice = ts.new_var();
    let zero = ts.new_var();
    let one = ts.new_var();
    let unknown = ts.new_var();
    let unknown_alias = ts.new_var();
    let init_var = ts.new_var();
    ts.next.reserve(init_var);
    let mut rst = Restore::new(&ts);
    rst.replace(twice, !inverted.lit());
    rst.replace(inverted, !root.lit());
    rst.replace(one, !zero.lit());
    rst.replace(zero, Lit::constant(false));
    rst.replace(unknown_alias, unknown.lit());
    let data = bincode::serialize(&rst).unwrap();
    let rst: Restore = bincode::deserialize(&data).unwrap();

    for value in [false, true] {
        let state = LitVec::from(Lit::new(root, value));
        let restored = rst.restore_eq_state(&state);
        let mut expected = LitVec::from([
            Lit::new(root, value),
            Lit::new(inverted, !value),
            Lit::new(twice, value),
            !zero.lit(),
            one.lit(),
        ]);
        expected.sort();
        assert_eq!(restored, expected);
    }
    let mut constants = LitVec::from([!zero.lit(), one.lit()]);
    constants.sort();
    assert_eq!(rst.restore_eq_state(&LitVec::new()), constants);
}

#[test]
fn lifting_preserves_inputs_constraints_prefix_helpers_and_backward_steps() {
    let mut ts = Transys::new();
    let input = ts.new_var();
    let lo = ts.new_var();
    let hi = ts.new_var();
    let helper = ts.new_var();
    let invariant_only = ts.new_var();
    let constrained = ts.new_var();
    let init_var = ts.new_var();
    ts.next.reserve(init_var);
    let next_hi = !ts.rel_mut().new_xnor(lo.lit(), hi.lit());
    let bad = ts.rel_mut().new_and([lo.lit(), hi.lit()]);
    ts.add_input(input);
    ts.add_latch(lo, Some(Lit::constant(false)), !lo.lit());
    ts.add_latch(hi, Some(Lit::constant(false)), next_hi);
    ts.add_latch(helper, Some(Lit::constant(true)), hi.lit());
    ts.add_latch(invariant_only, None, invariant_only.lit());
    // The hard trace must remain an induction query: init contradicts this
    // ordinary constraint, but there are valid non-initial failing paths.
    ts.add_latch(constrained, Some(Lit::constant(false)), constrained.lit());
    ts.constraint.extend([constrained.lit(), !input.lit()]);
    ts.bad.push(bad);
    let rst = Restore::new(&ts);
    ts.bad.push(helper.lit()); // Already-selected target and helper tail.

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("worker.inv");
    std::fs::write(&path, dump_record(&[invariant_only.lit()])).unwrap();
    for depth in [0, 1, 3] {
        let witness = hard_trace(
            HardTraceConfig {
                depth,
                invariant: vec![path.clone()],
            },
            ts.clone_deep(),
            rst.clone(),
        )
        .unwrap();
        assert_eq!(witness.len(), depth + 1);
        assert_eq!(witness.bad_id, 0);
        for frame in 0..=depth {
            assert_eq!(witness.input[frame], LitVec::from(!input.lit()));
            if frame < depth {
                assert!(witness.state[frame].contains(&!invariant_only.lit()));
                assert!(witness.state[frame].contains(&!helper.lit()));
            } else {
                assert!(
                    witness.state[frame]
                        .iter()
                        .all(|l| l.var() != invariant_only)
                );
                assert!(witness.state[frame].iter().all(|l| l.var() != helper));
            }

            // Independently check what each lifted cube implies, using only
            // the original combinational relation as the SAT background.
            let mut checker = CaDiCaL::new();
            ts.load_trans(&mut checker, false);
            let mut assump: Vec<_> = witness.state[frame]
                .iter()
                .chain(witness.input[frame].iter())
                .copied()
                .collect();
            assert!(checker.cad_solve(&assump));
            let mut required = ts.constraint.clone();
            if frame < depth {
                required.extend(ts.bad.iter().map(|b| !*b));
                required.push(!invariant_only.lit());
                required.extend(witness.state[frame + 1].iter().map(|l| ts.next(*l)));
            } else {
                required.push(bad);
            }
            for lit in required {
                assump.push(!lit);
                assert!(!checker.cad_solve(&assump), "frame {frame}, literal {lit}");
                assump.pop();
            }
        }
    }
}

#[test]
fn lifting_preserves_imported_invariants_as_clauses() {
    let mut ts = Transys::new();
    let input = ts.new_var();
    let a = ts.new_var();
    let b = ts.new_var();
    let toggle = ts.new_var();
    let init_var = ts.new_var();
    ts.next.reserve(init_var);
    ts.add_input(input);
    ts.add_latch(a, None, a.lit());
    ts.add_latch(b, None, b.lit());
    ts.add_latch(toggle, None, !toggle.lit());
    ts.constraint.push(a.lit());
    ts.bad.push(input.lit());
    let rst = Restore::new(&ts);

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("worker.inv");
    // The dumped blocked cube a & b represents the invariant clause !a | !b.
    // Since the model constrains a, preservation must retain !b; flattening the
    // clause into the two targets !a and !b would make lifting inconsistent.
    std::fs::write(&path, dump_record(&[a.lit(), b.lit()])).unwrap();
    let witness = hard_trace(
        HardTraceConfig {
            depth: 1,
            invariant: vec![path],
        },
        ts,
        rst,
    )
    .unwrap();
    assert!(witness.state[0].contains(&a.lit()));
    assert!(witness.state[0].contains(&!b.lit()));
    assert!(witness.state[1].iter().all(|l| l.var() != b));
}

#[test]
fn hard_trace_uses_steady_phase_without_activating_gate_init() {
    let mut ts = Transys::new();
    let input = ts.new_var();
    let initialized = ts.new_var();
    let toggle = ts.new_var();
    let init_var = ts.new_var();
    ts.next.reserve(init_var);
    ts.add_input(input);
    ts.add_latch(initialized, Some(input.lit()), Lit::constant(false));
    ts.add_latch(toggle, None, !toggle.lit());
    ts.bad.push(input.lit());
    let rst = Restore::new(&ts);

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("phase.inv");
    // Cube !phase & initialized denotes the clause phase | !initialized.
    // It is vacuous in the initialization phase and becomes !initialized in
    // every steady-state frame sampled by hard-trace.
    std::fs::write(&path, dump_record(&[!init_var.lit(), initialized.lit()])).unwrap();
    let witness = hard_trace(
        HardTraceConfig {
            depth: 1,
            invariant: vec![path],
        },
        ts,
        rst,
    )
    .unwrap();
    assert!(witness.state[0].contains(&!initialized.lit()));
    assert!(
        witness
            .state
            .iter()
            .flatten()
            .all(|lit| lit.var() != init_var)
    );
}

#[test]
fn lifted_simple_path_keeps_states_distinct_even_when_only_inputs_cause_failure() {
    let mut ts = Transys::new();
    let input = ts.new_var();
    let lo = ts.new_var();
    let hi = ts.new_var();
    let cleared = ts.new_var();
    let init_var = ts.new_var();
    ts.next.reserve(init_var);
    let next_hi = !ts.rel_mut().new_xnor(lo.lit(), hi.lit());
    ts.add_input(input);
    ts.add_latch(lo, None, !lo.lit());
    ts.add_latch(hi, None, next_hi);
    ts.add_latch(cleared, None, Lit::constant(false));
    ts.bad.push(input.lit());
    let rst = Restore::new(&ts);
    let witness = hard_trace(
        HardTraceConfig {
            depth: 3,
            invariant: vec![],
        },
        ts.clone_deep(),
        rst,
    )
    .unwrap();

    for j in 1..witness.len() {
        for i in 0..j {
            assert!(
                witness.state[i]
                    .iter()
                    .any(|l| witness.state[j].contains(&!*l)),
                "lifted frames {i} and {j} overlap"
            );
        }
    }
    for frame in 0..witness.len() {
        assert_eq!(
            witness.input[frame],
            LitVec::from(Lit::new(input, frame == 3))
        );
    }

    let mut uts = TransysUnroll::new(Arc::new(ts));
    uts.unroll_to(3);
    let mut checker = CaDiCaL::new();
    for frame in 0..witness.len() {
        uts.load_trans(&mut checker, frame, true);
        for lit in witness.state[frame]
            .iter()
            .chain(witness.input[frame].iter())
        {
            checker.add_clause(&[uts.lit_next(*lit, frame)]);
        }
    }
    assert!(checker.cad_solve(&[]));

    // Even with simple path preserved and no imported invariants, an omitted
    // assignment is not necessarily free at this timestamp: q' = 0 fixes it.
    assert!(witness.state[1].iter().all(|l| l.var() != cleared));
    let next_cleared = uts.lit_next(cleared.lit(), 1);
    assert!(checker.cad_solve(&[!next_cleared]));
    assert!(!checker.cad_solve(&[next_cleared]));
}

#[test]
fn hard_trace_sampling_rejects_a_path_that_must_repeat_a_state() {
    let mut ts = Transys::new();
    let input = ts.new_var();
    let toggle = ts.new_var();
    let init_var = ts.new_var();
    ts.next.reserve(init_var);
    ts.add_input(input);
    ts.add_latch(toggle, None, !toggle.lit());
    ts.bad.push(input.lit());
    let rst = Restore::new(&ts);
    assert!(
        hard_trace(
            HardTraceConfig {
                depth: 3,
                invariant: vec![],
            },
            ts,
            rst,
        )
        .is_none()
    );
}

#[test]
fn hard_trace_restores_scorr_constants_from_the_preprocessing_cache() {
    let (mut ots, _, _, _) = counter();
    let constant = ots.new_var();
    ots.add_latch(constant, Some(Lit::constant(false)), Lit::constant(false));
    let init_var = ots.new_var();
    ots.next.reserve(init_var);
    let bad = ots.bad[0];
    ots.bad[0] = ots.rel_mut().new_or([bad, constant.lit()]);
    let pp = PreprocConfig {
        prop: 0,
        local_proof: false,
        scorr: true,
        scorr_tl: 1,
        frts: false,
        frts_tl: 0,
        preproc_file: None,
        fake_preproc_wait: false,
    };
    let (ts, rst) = Transys::preproc(ots.clone_deep(), &pp, Restore::new(&ots));
    assert!(rst.try_forward(constant.lit()).is_none());
    let data = bincode::serialize(&(ts, rst)).unwrap();
    let (ts, rst) = bincode::deserialize(&data).unwrap();
    let witness = hard_trace(
        HardTraceConfig {
            depth: 3,
            invariant: vec![],
        },
        ts,
        rst,
    )
    .unwrap();
    for state in witness.state {
        assert!(state.contains(&!constant.lit()));
        assert!(state.iter().all(|l| ots.is_latch(l.var())));
    }
}

#[test]
fn ic3_dump_is_complete_and_uses_original_variable_ids() {
    let mut ots = Transys::new();
    for _ in 0..5 {
        let unused = ots.new_var();
        ots.add_input(unused);
    }
    let input = ots.new_var();
    let a = ots.new_var();
    let b = ots.new_var();
    let init_var = ots.new_var();
    ots.next.reserve(init_var);
    let bad = !ots.rel_mut().new_xnor(a.lit(), b.lit());
    ots.add_input(input);
    ots.add_latch(a, Some(Lit::constant(false)), input.lit());
    ots.add_latch(b, Some(Lit::constant(false)), input.lit());
    ots.bad.push(bad);

    let pp = PreprocConfig {
        prop: 0,
        local_proof: false,
        scorr: false,
        scorr_tl: 0,
        frts: false,
        frts_tl: 0,
        preproc_file: None,
        fake_preproc_wait: false,
    };
    let (ts, rst) = Transys::preproc(ots.clone_deep(), &pp, Restore::new(&ots));
    assert_ne!(rst.forward(a.lit()).var(), a);
    assert_ne!(rst.forward(b.lit()).var(), b);

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("worker.inv");
    let mut ic3 = IC3::new(
        IC3Config {
            inv_dump: Some(path.clone()),
            time_limit: 5,
            ..Default::default()
        },
        ts,
        ots.clone_deep(),
        rst,
    );
    assert!(matches!(ic3.check(), McResult::Safe));
    ic3.statistic();

    let data = std::fs::read(path).unwrap();
    assert!(!data.is_empty());
    let mut offset = 0;
    let mut records = 0;
    while offset < data.len() {
        let size = u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap()) as usize;
        offset += 4;
        for pos in (offset..offset + size * 4).step_by(4) {
            let raw = i32::from_le_bytes(data[pos..pos + 4].try_into().unwrap());
            assert!([a.0, b.0].contains(&raw.unsigned_abs()));
        }
        offset += size * 4;
        records += 1;
    }
    assert_eq!(offset, data.len());
    assert!(records > 0);
}

#[test]
fn depth_zero_counterexample_writes_an_empty_completed_dump() {
    let mut ts = Transys::new();
    let latch = ts.new_var();
    let init_var = ts.new_var();
    ts.next.reserve(init_var);
    ts.add_latch(latch, Some(Lit::constant(true)), latch.lit());
    ts.bad.push(latch.lit());
    let rst = Restore::new(&ts);

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("depth-zero.inv");
    let mut ic3 = IC3::new(
        IC3Config {
            pred_prop: true,
            inv_dump: Some(path.clone()),
            ..Default::default()
        },
        ts.clone_deep(),
        ts,
        rst,
    );
    assert!(matches!(ic3.check(), McResult::Unsafe(0)));
    ic3.statistic();
    assert_eq!(std::fs::read(path).unwrap(), []);
}

#[test]
fn ic3_dump_discards_invariants_with_post_restore_inn_variables() {
    let mut ts = Transys::new();
    let a = ts.new_var();
    let b = ts.new_var();
    let init_var = ts.new_var();
    ts.next.reserve(init_var);
    ts.add_latch(a, Some(b.lit()), Lit::constant(false));
    ts.add_latch(b, Some(Lit::constant(false)), Lit::constant(false));
    ts.bad.push(a.lit());
    let rst = Restore::new(&ts);

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("inn.inv");
    let mut ic3 = IC3::new(
        IC3Config {
            inn: true,
            inv_dump: Some(path.clone()),
            time_limit: 5,
            ..Default::default()
        },
        ts.clone_deep(),
        ts,
        rst,
    );
    assert!(matches!(ic3.check(), McResult::Safe));
    ic3.statistic();

    let data = std::fs::read(path).unwrap();
    let mut offset = 0;
    while offset < data.len() {
        let size = u32::from_le_bytes(data[offset..offset + 4].try_into().unwrap()) as usize;
        offset += 4;
        for pos in (offset..offset + size * 4).step_by(4) {
            let raw = i32::from_le_bytes(data[pos..pos + 4].try_into().unwrap());
            assert!(raw.unsigned_abs() <= init_var.0);
        }
        offset += size * 4;
    }
    assert_eq!(offset, data.len());
}

#[test]
fn hard_trace_is_a_standalone_command_with_repeated_dump_inputs() {
    let dir = tempfile::tempdir().unwrap();
    let model = dir.path().join("counter.btor2");
    let first = dir.path().join("first.inv");
    let second = dir.path().join("second.inv");
    std::fs::write(
        &model,
        "1 sort bitvec 1\n\
         2 state 1 lo\n\
         3 state 1 hi\n\
         4 zero 1\n\
         5 init 1 2 4\n\
         6 init 1 3 4\n\
         7 not 1 2\n\
         8 next 1 2 7\n\
         9 xor 1 2 3\n\
         10 next 1 3 9\n\
         11 and 1 2 3\n\
         12 bad 11 target\n",
    )
    .unwrap();
    std::fs::write(&first, []).unwrap();
    std::fs::write(&second, []).unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .args([
            "hard-trace",
            model.to_str().unwrap(),
            "--prop",
            "0",
            "--no-scorr",
            "--no-frts",
            "--invariant",
            first.to_str().unwrap(),
            "--invariant",
            second.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(10));
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.starts_with("sat\nb0\n#0\n"), "{stdout}");

    let witness = dir.path().join("hard-trace.wit");
    let vcd = dir.path().join("hard-trace.vcd");
    std::fs::write(&witness, stdout).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("witness-vcd")
        .args([&model, &witness, &vcd])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let vcd = std::fs::read_to_string(vcd).unwrap();
    assert!(vcd.contains(" lo $end"));
    assert!(vcd.contains(" hi $end"));
    assert!(vcd.contains("#4"));
}

#[test]
fn unknown_solver_result_flushes_output_then_signals_itself() {
    let dir = tempfile::tempdir().unwrap();
    let model = dir.path().join("unknown.btor2");
    std::fs::write(
        &model,
        "1 sort bitvec 1\n\
         2 state 1 x\n\
         3 zero 1\n\
         4 init 1 2 3\n\
         5 next 1 2 2\n\
         6 bad 2 target\n",
    )
    .unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .args([
            "check",
            model.to_str().unwrap(),
            "--prop",
            "0",
            "--no-scorr",
            "--no-frts",
            "kind",
            "--end",
            "0",
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.signal(), Some(nix::libc::SIGTERM));
    assert_eq!(String::from_utf8(output.stdout).unwrap(), "UNKNOWN\n");
}
