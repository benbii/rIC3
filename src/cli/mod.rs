mod check;
mod local_proof;
mod vcd;

use check::CheckConfig;
use clap::{Parser, Subcommand};
use rIC3::config::EngineConfig;
use std::{num::NonZeroUsize, path::PathBuf};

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
    /// Verify properties for AIGER/BTOR files
    Check {
        #[command(flatten)]
        chk: CheckConfig,

        #[command(subcommand)]
        cfg: EngineConfig,
    },

    /// Check a BTOR2 model and write proof candidates and traces to ric3proj/local-proof
    LocalProof {
        /// BTOR2 model with assertion labels and signal symbols
        #[arg(value_name = "MODEL", value_hint = clap::ValueHint::FilePath)]
        model: PathBuf,

        /// Number of induction transitions
        #[arg(long, default_value = "2", value_name = "N")]
        depth: NonZeroUsize,
    },
}

pub fn cli_main() -> anyhow::Result<()> {
    match Cli::parse().command {
        Commands::Check { chk, cfg } => check::check(chk, cfg),
        Commands::LocalProof { model, depth } => local_proof::run(&model, depth.get()),
    }
}
