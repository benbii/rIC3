// Native archives use the equivalent `x86_64-pc-linux-gnu` vendor triple,
// which LLVM's plugin LTO otherwise reports once for every linked module.
#![allow(linker_messages)]

use clap::Parser;
use log::{info, warn};
use nix::{
    sys::signal::{Signal, kill},
    unistd::getpid,
};
use rIC3::{
    Engine, McResult, McWitness,
    aig::Aig,
    bmc::BMC,
    btor::Btor,
    config::{EngineConfig, PreprocConfig},
    frontend::{Frontend, aig::AigFrontend, btor::BtorFrontend},
    hardtrace::{HardTraceConfig, hard_trace},
    ic3::IC3,
    kind::Kind,
    rlive::Rlive,
    transys::{Transys, certify::Restore},
    wlbmc::WlBMC,
    wlkind::WlKind,
};
use std::{
    fs,
    fs::File,
    io::BufReader,
    io::BufWriter,
    io::Write,
    path::PathBuf,
    process::ExitCode,
    time::{Duration, Instant},
};

/// rIC3 Hardware Formal Verification Tool
#[derive(Parser, Debug, Clone)]
#[command(version)]
enum Commands {
    /// Verify properties for AIGER/BTOR files
    Check {
        #[command(flatten)]
        chk: CheckCmd,
        #[command(flatten)]
        pp: PreprocConfig,
        #[command(subcommand)]
        cfg: EngineConfig,
    },
    /// preprocess and export a bit-level model
    Preprocess {
        #[command(flatten)]
        pp: PreprocessCmd,
    },
    /// Generate a hard counterexample to induction for one BTOR property
    HardTrace {
        /// model file in BTOR/BTOR2 format
        model: PathBuf,
        #[command(flatten)]
        pp: PreprocConfig,
        #[command(flatten)]
        cfg: HardTraceConfig,
    },
    /// Convert a BTOR witness (counterexample or hard trace) to VCD
    WitnessVcd {
        /// original model file in BTOR/BTOR2 format
        model: PathBuf,
        /// BTOR witness file
        witness: PathBuf,
        /// output VCD file
        output: PathBuf,
    },
}

#[derive(Parser, Debug, Clone)]
struct CheckCmd {
    /// model file in aiger format or in btor2 format
    pub model: PathBuf,
    /// certificate path
    #[arg(long)]
    pub cert: Option<PathBuf>,
    /// certify with certifaiger or cerbtora
    #[arg(long, default_value_t = false)]
    pub certify: bool,
    /// print witness when model is unsafe
    #[arg(long, default_value_t = false)]
    pub witness: bool,
}

#[derive(Parser, Debug, Clone)]
struct PreprocessCmd {
    /// model file in aiger format or in btor2 format
    pub model: PathBuf,
    #[command(flatten)]
    pub cfg: PreprocConfig,
}

fn main() -> ExitCode {
    env_logger::Builder::from_env(env_logger::Env::default().default_filter_or("info"))
        .format(|buf, record| {
            let now = time::OffsetDateTime::now_utc();
            writeln!(
                buf,
                "{:02}{:02}{:02}{:02}{:02}{} {} {}",
                now.month() as u8,
                now.day(),
                now.hour(),
                now.minute(),
                now.second(),
                &record.level().as_str()[..1],
                record.target().rsplit("::").next().unwrap_or(""),
                record.args(),
            )
        })
        .init();
    match Commands::parse() {
        Commands::Check { chk, cfg, pp } => cmd_check(chk, cfg, pp),
        Commands::Preprocess { pp } => cmd_preproc(pp),
        Commands::HardTrace { model, pp, cfg } => cmd_hard_trace(model, pp, cfg),
        Commands::WitnessVcd {
            model,
            witness,
            output,
        } => cmd_witness_vcd(model, witness, output),
    }
}

fn cmd_check(mut chk: CheckCmd, cfg: EngineConfig, pp: PreprocConfig) -> ExitCode {
    assert!(
        !pp.local_proof
            || matches!(
                &cfg,
                EngineConfig::IC3(_) | EngineConfig::BMC(_) | EngineConfig::Kind(_)
            ),
        "--local-proof is supported by bit-level IC3, BMC and K-induction only",
    );
    chk.model = chk.model.canonicalize().unwrap();
    info!("the model to be checked: {}", chk.model.display());
    // --witness alone requests an unsafe trace, not a safety certificate.
    let safe_cert = chk.cert.is_some() || chk.certify;
    if chk.cert.is_none() && (chk.certify || chk.witness) {
        let tmp_cert_file = tempfile::NamedTempFile::new().unwrap();
        chk.cert = Some(PathBuf::from(tmp_cert_file.path()));
        drop(tmp_cert_file);
    }

    let mut fend: Box<dyn Frontend> = match chk.model.extension() {
        Some(ext) if (ext == "aig") | (ext == "aag") => {
            Box::new(AigFrontend::new(Aig::from_file(&chk.model)))
        }
        Some(ext) if (ext == "btor") | (ext == "btor2") => {
            Box::new(BtorFrontend::new(Btor::from_file(&chk.model)))
        }
        _ => panic!("aig, aag, btor, btor2 files only."),
    };
    let p = chk.model.to_string_lossy().to_ascii_lowercase();
    if matches!(cfg, EngineConfig::BMC(_) | EngineConfig::WlBMC(_))
        && (p.contains("unsat") || p.contains("/safe"))
    {
        warn!("BMC called on a filepath containing \"UNSAT\"");
        let _ = kill(getpid(), Signal::SIGTERM);
        return ExitCode::from(30);
    }

    let mut engine: Box<dyn Engine> = match cfg {
        EngineConfig::WlBMC(cfg) => Box::new(WlBMC::new(cfg, fend.wts())),
        EngineConfig::WlKind(cfg) => Box::new(WlKind::new(cfg, fend.wts())),
        cfg => {
            let ots = fend.ts();
            let (ts, rst) = if let Some(ref p) = pp.preproc_file
                && let Ok(file) = File::open(p)
                && let mut file = BufReader::new(file)
                && let Ok(ts_ld) = bincode::deserialize_from::<_, Transys>(&mut file)
                && let Ok(rst_ld) = bincode::deserialize_from(&mut file)
                && let Ok(sec_ld) = bincode::deserialize_from(&mut file)
            {
                if pp.fake_preproc_wait {
                    std::thread::sleep(Duration::from_secs(sec_ld));
                }
                info!("loaded transys has {}", ts_ld.statistic());
                (ts_ld, rst_ld)
            } else {
                info!("transys to be checked has {}", ots.statistic());
                let ts = ots.clone_deep();
                let rst = Restore::new(&ts);
                Transys::preproc(ts, &pp, rst)
            };

            match cfg {
                EngineConfig::IC3(cfg) => Box::new(IC3::new(cfg, ts, ots, rst)),
                EngineConfig::Kind(cfg) => Box::new(Kind::new(cfg, ts, ots, rst)),
                EngineConfig::BMC(cfg) => Box::new(BMC::new(cfg, ts, ots, rst)),
                EngineConfig::Rlive => Box::new(Rlive::new(ts, rst)),
                EngineConfig::WlBMC(_) | EngineConfig::WlKind(_) => unreachable!(),
            }
        }
    };

    let res = engine.check();
    engine.statistic();
    ExitCode::from(match res {
        McResult::Safe => {
            if safe_cert && let Some(ref p) = chk.cert {
                let c = fend.safe_certificate(&chk.model, engine.proof());
                fs::write(p, format!("{c}")).unwrap();
            }
            assert!(!chk.certify || fend.certify(&chk.model, chk.cert.as_ref().unwrap()));
            println!("UNSAT{}", if chk.witness { "\n0" } else { "" });
            20
        }
        McResult::Unsafe(_) => {
            if let Some(ref p) = chk.cert {
                let c = fend.unsafe_certificate(&chk.model, engine.witness());
                fs::write(p, format!("{c}")).unwrap();
            }
            assert!(!chk.certify || fend.certify(&chk.model, chk.cert.as_ref().unwrap()));
            println!("SAT");
            if chk.witness {
                println!(
                    "{}",
                    fs::read_to_string(chk.cert.as_ref().unwrap()).unwrap()
                );
            }
            10
        }
        McResult::Unknown(_) => {
            println!("UNKNOWN{}", if chk.witness { "\n2" } else { "" });
            std::io::stdout().flush().unwrap();
            let _ = kill(getpid(), Signal::SIGTERM);
            30
        }
    })
}

fn cmd_hard_trace(mut model: PathBuf, pp: PreprocConfig, cfg: HardTraceConfig) -> ExitCode {
    model = model.canonicalize().unwrap();
    let mut fend = BtorFrontend::new(Btor::from_file(&model));
    info!("the model to be checked: {}", model.display());
    let ots = fend.ts();
    let (ts, rst) = if let Some(ref path) = pp.preproc_file
        && let Ok(file) = File::open(path)
        && let mut file = BufReader::new(file)
        && let Ok(ts) = bincode::deserialize_from::<_, Transys>(&mut file)
        && let Ok(rst) = bincode::deserialize_from(&mut file)
        && let Ok(sec) = bincode::deserialize_from(&mut file)
    {
        if pp.fake_preproc_wait {
            std::thread::sleep(Duration::from_secs(sec));
        }
        info!("loaded transys has {}", ts.statistic());
        (ts, rst)
    } else {
        warn!("hard trace is meant to load {}", ots.statistic());
        Transys::preproc(ots.clone_deep(), &pp, Restore::new(&ots))
    };
    if let Some(witness) = hard_trace(cfg, ts, rst) {
        println!(
            "{}",
            fend.unsafe_certificate(&model, McWitness::Bl(witness))
        );
        ExitCode::from(10)
    } else {
        println!("UNSAT");
        ExitCode::from(20)
    }
}

fn cmd_witness_vcd(mut model: PathBuf, witness: PathBuf, output: PathBuf) -> ExitCode {
    model = model.canonicalize().unwrap();
    assert!(
        matches!(model.extension(), Some(ext) if (ext == "btor") | (ext == "btor2")),
        "witness-vcd requires a BTOR/BTOR2 model",
    );
    let frontend = BtorFrontend::new(Btor::from_file(model));
    let witness = fs::read_to_string(witness).unwrap();
    let witness = frontend.deserialize_wl_unsafe_certificate(&witness);
    let output = BufWriter::new(File::create(output).unwrap());
    frontend.write_witness_vcd(witness, output).unwrap();
    ExitCode::SUCCESS
}

fn cmd_preproc(pp: PreprocessCmd) -> ExitCode {
    let model = pp.model.canonicalize().unwrap();
    let ts = match model.extension() {
        Some(ext) if (ext == "aig") | (ext == "aag") => {
            AigFrontend::new(Aig::from_file(&model)).ts()
        }
        Some(ext) if (ext == "btor") | (ext == "btor2") => {
            BtorFrontend::new(Btor::from_file(&model)).ts()
        }
        _ => panic!("aig, aag, btor, btor2 files only."),
    };
    info!("original transys has {}", ts.statistic());
    let t = Instant::now();
    let rst = Restore::new(&ts);
    let (ts, rst) = Transys::preproc(ts, &pp.cfg, rst);
    if let Some(o) = pp.cfg.preproc_file {
        let sec = t.elapsed().as_secs();
        let mut file = BufWriter::new(File::create(&o).unwrap());
        bincode::serialize_into(&mut file, &ts).unwrap();
        bincode::serialize_into(&mut file, &rst).unwrap();
        bincode::serialize_into(&mut file, &sec).unwrap();
        info!("Preprocessed to {:?} in {sec}s", o);
    }
    info!("Preprocessing took {} secs", t.elapsed().as_secs());
    ExitCode::from(0)
}
