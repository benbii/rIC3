mod build;
mod cache;
mod check;
mod cill;
mod clean;
mod run;
mod vcd;
mod yosys;

use crate::cli::{
    cache::DutHash,
    check::CheckConfig,
    cill::{CIllCommands, cill},
};
use anyhow::Context;
use clap::{Parser, Subcommand};
use giputils::hash::GHashSet;
use rIC3::config::EngineConfig;
use serde::Deserialize;
use std::{
    fs,
    iter::once,
    path::{Path, PathBuf},
};

/// rIC3 Hardware Formal Verification Tool
#[derive(Parser, Debug, Clone)]
#[command(
    version,
    about,
    after_help = "Copyright (C) 2023 - Present, Yuheng Su <gipsyh.icu@gmail.com>. All rights reserved."
)]
pub struct Cli {
    #[command(subcommand)]
    pub command: Commands,
}

#[derive(Subcommand, Debug, Clone)]
pub enum Commands {
    /// Run verification using 'ric3.toml' (requires the file in the current directory)
    Run,

    /// Verify properties for AIGER/BTOR files
    Check {
        #[command(flatten)]
        chk: CheckConfig,

        #[command(subcommand)]
        cfg: EngineConfig,
    },

    /// Clean up verification cache (ric3proj)
    Clean,

    /// Build ric3proj with ric3.toml
    Build,

    /// CTI Guided Interactive Lemma Generation
    #[command(subcommand_precedence_over_arg = true)]
    Cill {
        /// Project directory (defaults to the current directory)
        #[arg(value_name = "PATH", value_hint = clap::ValueHint::DirPath)]
        path: Option<PathBuf>,

        #[command(subcommand)]
        cmd: CIllCommands,
    },
}

pub fn cli_main() -> anyhow::Result<()> {
    let cli = Cli::parse();
    match cli.command {
        Commands::Run => run::run(),
        Commands::Build => build::build(),
        Commands::Check { chk, cfg } => check::check(chk, cfg),
        Commands::Clean => clean::clean(),
        Commands::Cill { path, cmd } => {
            if let Some(path) = path {
                std::env::set_current_dir(&path).with_context(|| {
                    format!("cannot enter CIll project directory {}", path.display())
                })?;
            }
            cill(cmd)
        }
    }
}

#[derive(Deserialize, Debug)]
pub struct Ric3Config {
    dut: Dut,
    trace: Option<VcdConfig>,
    modeling: Modeling,
}

#[derive(Deserialize, Debug, Clone)]
pub struct VcdConfig {
    top: Option<String>,
}

impl Ric3Config {
    fn from_file<P: AsRef<Path>>(p: P) -> anyhow::Result<Self> {
        let config_content = fs::read_to_string(p)?;
        let config: Self = toml::from_str(&config_content)?;
        config.dut.validate()?;
        Ok(config)
    }
}

#[derive(Deserialize, Debug)]
struct Dut {
    reset: Option<String>,
    top: String,
    files: Vec<PathBuf>,
    include_files: Option<Vec<PathBuf>>,
}

#[derive(Deserialize, Debug)]
struct Modeling {
    parser: Parse,
}

#[derive(Deserialize, Debug)]
#[allow(non_camel_case_types)]
enum Parse {
    yosys,
    yosys_slang,
}

impl Dut {
    fn src(&self) -> Vec<PathBuf> {
        self.files
            .iter()
            .chain(self.include_files.iter().flatten())
            .cloned()
            .chain(once(PathBuf::from("ric3.toml")))
            .collect()
    }

    fn src_hash(&self) -> anyhow::Result<DutHash> {
        DutHash::new(&self.src())
    }

    fn validate(&self) -> anyhow::Result<()> {
        if self.files.is_empty() {
            anyhow::bail!("dut files cannot be empty");
        }
        let mut seen_names = GHashSet::new();
        let files = self.src();
        for file in files.iter() {
            if !file.exists() {
                anyhow::bail!("file not found: {:?}", file);
            }
            if let Some(name) = file.file_name() {
                if !seen_names.insert(name) {
                    anyhow::bail!("duplicate file name found: {:?}", name);
                }
            } else {
                anyhow::bail!("invalid file path: {:?}", file);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cill_accepts_commands_with_or_without_project_directory() {
        for path in [None, Some("project with spaces")] {
            for command in ["check", "select", "abort", "set-ind-depth"] {
                let mut args = vec!["ric3", "cill"];
                args.extend(path);
                args.push(command);
                if command == "select" {
                    args.push("7");
                }
                if command == "set-ind-depth" {
                    args.push("5");
                }
                let cli = Cli::try_parse_from(args).unwrap();
                let Commands::Cill { path: parsed, cmd } = cli.command else {
                    panic!("expected cill");
                };
                assert_eq!(parsed, path.map(PathBuf::from));
                assert!(matches!(
                    (command, cmd),
                    ("check", CIllCommands::Check)
                        | ("select", CIllCommands::Select { id: 7 })
                        | ("abort", CIllCommands::Abort)
                        | ("set-ind-depth", CIllCommands::SetIndDepth { num: 5 })
                ));
            }
        }
    }
}
