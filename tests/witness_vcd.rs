use rIC3::btor::Btor;
use std::{fs, process::Command};

const MODEL: &str = "1 sort bitvec 1
2 input 1 top.in
3 state 1 top.q
4 xor 1 2 3 top.xor
5 and 1 2 3 top.child.and
6 next 1 3 4
7 bad 4 target
8 uext 1 2 0 top.childish.decoy
9 uext 1 2 0 _witness_.hidden
";

const WITNESS: &str = "sat
b0
#0
0 1
@0
0 0
#1
0 x
@1
0 1
.
";

fn signal_id<'a>(vcd: &'a str, name: &str) -> &'a str {
    vcd.lines()
        .find_map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            if fields.len() == 6 && fields[0] == "$var" && fields[4] == name {
                Some(fields[3])
            } else {
                None
            }
        })
        .unwrap_or_else(|| panic!("missing VCD signal {name}"))
}

fn frame_value(vcd: &str, frame: usize, id: &str) -> Option<String> {
    let mut current = None;
    for line in vcd.lines() {
        if let Some(timestamp) = line.strip_prefix('#') {
            current = timestamp.parse().ok();
            continue;
        }
        if current == Some(frame)
            && let Some((value, value_id)) = line.split_once(' ')
            && value_id == id
        {
            return Some(value.to_string());
        }
    }
    None
}

#[test]
fn witness_vcd_retains_symbols_reconstructs_terms_and_clears_unknown_frames() {
    let dir = tempfile::tempdir().unwrap();
    let model = dir.path().join("named.btor2");
    let witness = dir.path().join("trace.wit");
    let output = dir.path().join("trace.vcd");
    fs::write(&model, MODEL).unwrap();
    fs::write(&witness, WITNESS).unwrap();

    let btor = Btor::from_file(&model);
    // assert_eq!(btor.prop_labels, ["target"]);
    assert!(
        btor.symbols
            .values()
            .flatten()
            .any(|name| name == "top.child.and")
    );

    let result = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("witness-vcd")
        .args([&model, &witness, &output])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );

    let vcd = fs::read_to_string(output).unwrap();
    assert!(vcd.contains("$timescale 1 ns $end"));
    assert!(vcd.contains("$scope module top $end"));
    assert!(vcd.contains("$scope module child $end"));
    assert!(vcd.contains(" decoy $end"));
    assert!(!vcd.contains(" hidden $end"));
    let xor = signal_id(&vcd, "xor");
    let and = signal_id(&vcd, "and");
    assert_eq!(frame_value(&vcd, 0, xor).as_deref(), Some("b1"));
    assert_eq!(frame_value(&vcd, 0, and).as_deref(), Some("b0"));
    assert_eq!(frame_value(&vcd, 1, xor).as_deref(), Some("bx"));
    assert_eq!(frame_value(&vcd, 1, and).as_deref(), Some("bx"));
    assert!(vcd.contains("#2"));
}

#[test]
fn engine_counterexample_uses_the_same_witness_vcd_boundary() {
    let dir = tempfile::tempdir().unwrap();
    let model = dir.path().join("named.btor2");
    let witness = dir.path().join("counterexample.wit");
    let output = dir.path().join("counterexample.vcd");
    fs::write(&model, MODEL).unwrap();

    let result = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("check")
        .arg(&model)
        .args(["--no-scorr", "--no-frts"])
        .arg("--cert")
        .arg(&witness)
        .args(["bmc", "--end", "0"])
        .output()
        .unwrap();
    assert_eq!(
        result.status.code(),
        Some(10),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );

    let result = Command::new(env!("CARGO_BIN_EXE_ric3"))
        .arg("witness-vcd")
        .args([&model, &witness, &output])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let vcd = fs::read_to_string(output).unwrap();
    assert!(vcd.contains(" in $end"));
    assert!(vcd.contains(" q $end"));
    assert!(vcd.contains(" xor $end"));
    assert!(vcd.contains("#1"));
}
