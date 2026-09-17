#!/usr/bin/env python3

"""Compile a SystemVerilog DUT to BTOR using CIll's frozen Yosys flow."""

import argparse
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path


def load_config(path: Path) -> tuple[list[Path], list[Path], str | None, str]:
    with path.open("rb") as config_file:
        config = tomllib.load(config_file)

    try:
        files = config["files"]
        top = config["top"]
    except KeyError as error:
        raise ValueError(f"missing required config key: {error.args[0]}") from None

    include_files = config.get("include_files", [])
    reset = config.get("reset")
    if not isinstance(files, list) or not all(isinstance(item, str) for item in files):
        raise ValueError("files must be an array of paths")
    if not isinstance(include_files, list) or not all(
        isinstance(item, str) for item in include_files
    ):
        raise ValueError("include_files must be an array of paths")
    if not isinstance(top, str):
        raise ValueError("top must be a string")
    if reset is not None and not isinstance(reset, str):
        raise ValueError("reset must be a string")

    base = path.parent
    return (
        [base / item for item in files],
        [base / item for item in include_files],
        reset,
        top,
    )


def yosys_commands(files: list[Path], reset: str | None, top: str) -> list[str]:
    read = "read_slang -Wnone -D FORMAL -D YOSYS_SLANG"
    read += " " + " ".join(path.name for path in files)
    commands = [
        read,
        f"prep -flatten -top {top}",
        "hierarchy -smtcheck -nokeep_prints",
        "scc -select; simplemap; select -clear",
        "memory_nordff",
    ]
    if reset is not None:
        if reset.startswith("!"):
            commands.append(f"fminit -seq {reset[1:]} 0,1")
        else:
            commands.append(f"fminit -seq {reset} 1,0")
    commands.extend(
        [
            "chformal -cover -remove",
            "chformal -early",
            "async2sync",
            "formalff -clk2ff -ff2anyinit -hierarchy -assume",
            "memory_map -formal",
            "dffunmap",
            "setundef -undriven -anyseq",
            "opt -fast",
            "opt_clean",
            "delete -output",
            "rename -witness",
            "check",
            "write_rtlil ../dut.il",
            "write_btor -ywmap ../dut.ywb -i ../dut.info ../dut.btor",
        ]
    )
    return commands


def compile_btor(config_path: Path, output: Path) -> None:
    config_path = config_path.resolve(strict=True)
    output = output.resolve()
    files, include_files, reset, top = load_config(config_path)

    for source in files + include_files:
        if not source.is_file():
            raise ValueError(f"source file does not exist: {source}")

    if output == Path(output.anchor) or output == config_path.parent:
        raise ValueError(f"refusing to replace unsafe output directory: {output}")
    if output.exists():
        shutil.rmtree(output)
    source_dir = output / "src"
    source_dir.mkdir(parents=True)

    for source in files + include_files:
        shutil.copy2(source, source_dir / source.name)

    commands = yosys_commands(files, reset, top)
    subprocess.run(
        ["yosys", "-m", "slang", "-p", " ; ".join(commands)],
        cwd=source_dir,
        check=True,
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description="compile a SystemVerilog DUT with the frozen CIll Yosys-Slang flow"
    )
    parser.add_argument("config", type=Path, help="flat TOML DUT configuration")
    parser.add_argument("output", type=Path, help="output directory to replace")
    args = parser.parse_args()
    try:
        compile_btor(args.config, args.output)
    except (OSError, ValueError, tomllib.TOMLDecodeError, subprocess.CalledProcessError) as error:
        print(f"compile-btor: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
