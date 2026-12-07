from __future__ import annotations

import re
from bisect import bisect_right
from pathlib import Path
from typing import List, Sequence, Tuple

try:
    from mcp.server.mcpserver import MCPServer
except ModuleNotFoundError as exc:
    if exc.name != "mcp.server.mcpserver":
        raise
    from mcp.server.fastmcp import FastMCP as MCPServer
from vcdvcd import VCDVCD


def _strip_end_prefix(name: str) -> str:
    """Remove '$end.' prefix from signal name if present."""
    if name.startswith("$end."):
        return name[5:]
    return name


def _load_vcd_signals(vcd_path: str) -> List[str]:
    vcd = VCDVCD(vcd_path, only_sigs=True)
    signals = [_strip_end_prefix(s) for s in getattr(vcd, "signals", [])]
    return sorted(signals)


def _resolve_signal_name(available: Sequence[str], name: str) -> str:
    if name in available:
        return name
    if name.startswith("/") and name[1:] in available:
        return name[1:]
    if not name.startswith("/") and ("/" + name) in available:
        return "/" + name

    lower_map = {sig.lower(): sig for sig in available}
    if name.lower() in lower_map:
        return lower_map[name.lower()]

    raise ValueError(f"Signal not found: {name}")


def _expand_signal_names(
    available: Sequence[str], requested: Sequence[str]
) -> Tuple[List[str], List[str]]:
    """Returns (resolved_signals, not_found_signals)."""
    resolved: List[str] = []
    not_found: List[str] = []
    for name in requested:
        try:
            resolved.append(_resolve_signal_name(available, name))
            continue
        except ValueError:
            pass

        # Suffix match, like the reference script (e.g. "clock" matches "uut.clock")
        # Prefer '.' hierarchy but also accept '/' separators.
        suffix_matches = [
            sig
            for sig in available
            if sig.endswith("." + name) or sig.endswith("/" + name)
        ]
        if not suffix_matches:
            not_found.append(name)
            continue

        # Deterministic order, while still respecting the user's requested ordering.
        resolved.extend(sorted(suffix_matches))

    # De-duplicate while preserving order.
    seen: set[str] = set()
    out: List[str] = []
    for s in resolved:
        if s in seen:
            continue
        seen.add(s)
        out.append(s)
    return out, not_found


def _extract_time_markers(vcd_path: str) -> List[int]:
    """Return all VCD time markers (#<time>) in file order, after $enddefinitions."""
    times: List[int] = []
    start_parsing = False
    with open(vcd_path, "r", encoding="utf-8", errors="replace") as f:
        for raw in f:
            line = raw.strip()
            if not start_parsing:
                if line.startswith("$enddefinitions"):
                    start_parsing = True
                continue

            if line.startswith("#"):
                try:
                    times.append(int(line[1:]))
                except ValueError:
                    # Ignore malformed time markers.
                    continue
    return times


def _sample_times(vcd_path: str) -> List[int]:
    times = _extract_time_markers(vcd_path)
    if not times:
        raise ValueError("No timepoints found in VCD")
    times = times[:-1]
    return times


def _trace_kind(vcd_path: str) -> str:
    path = Path(vcd_path)
    name = path.name.lower()
    if path.parent.name == "cti" or "cti" in name:
        return "CTI"
    if "cex" in name:
        return "CEX"
    return "formal trace"


def _step_role(kind: str, step: int, num_steps: int) -> str:
    if step == num_steps - 1:
        return "assertion failure" if kind in ("CTI", "CEX") else "final step"
    if kind == "CTI":
        return "hard-trace prefix"
    if kind == "CEX":
        return "reachable prefix"
    return "prefix"


def _build_tv_index(tv: Sequence[Tuple[int, str]]) -> Tuple[List[int], List[str]]:
    times: List[int] = []
    values: List[str] = []
    for t, v in tv:
        times.append(int(t))
        values.append(v)
    return times, values


def _value_at(times: Sequence[int], values: Sequence[str], t: int) -> str:
    # Rightmost index where times[idx] <= t
    idx = bisect_right(times, t) - 1
    if idx < 0:
        return "x"
    return values[idx]


def _normalize_bits(value: str, width: int) -> str:
    bits = str(value).strip().lower()
    if bits.startswith("0b"):
        bits = bits[2:]
    elif bits.startswith("b"):
        bits = bits[1:]
    if not bits or any(bit not in "01xz" for bit in bits):
        raise ValueError(f"Not a binary VCD value: {value}")
    # VCD abbreviates leading zeros, or repeats a leading X/Z.
    fill = bits[0] if bits[0] in "xz" else "0"
    return bits.rjust(width, fill)[-width:]


def _format_value(bits: str) -> Tuple[str, bool]:
    """Return the display value and whether a mixed hex digit zero-filled X/Z."""
    if len(bits) <= 8:
        return "b" + bits, False
    digits: List[str] = []
    zero_filled = False
    for end in range(len(bits), 0, -4):
        nibble = bits[max(0, end - 4):end]
        unknown = any(bit in "xz" for bit in nibble)
        known = any(bit in "01" for bit in nibble)
        if not known:
            digits.append("z" if all(bit == "z" for bit in nibble) else "x")
        else:
            zero_filled |= unknown
            digits.append(format(int(nibble.replace("x", "0").replace("z", "0"), 2), "x"))
    return "h" + "".join(reversed(digits)), zero_filled


def _select_signals(available: Sequence[str], requested: Sequence[str]):
    """Resolve ordinary names first; slices are display views of existing signals."""
    selected = []
    not_found = []
    seen = set()
    for name in requested:
        matches, _ = _expand_signal_names(available, [name])
        bounds = None
        if not matches:
            selection = re.fullmatch(r"(.+)\[(\d+)(?::(\d+))?\]", name)
            if selection:
                base, high, low = selection.groups()
                bounds = (int(high), int(low if low is not None else high))
                bases = {sig: re.sub(r"\[\d+:\d+\]$", "", sig) for sig in available}
                resolved, _ = _expand_signal_names(sorted(set(bases.values())), [base])
                matches = [sig for base_name in resolved for sig in available if bases[sig] == base_name]
        if not matches and name not in not_found:
            not_found.append(name)
        for signal in matches:
            label = signal
            if bounds is not None:
                base = re.sub(r"\[\d+:\d+\]$", "", signal)
                label = f"{base}[{bounds[0]}:{bounds[1]}]"
            if label not in seen:
                selected.append((label, signal, bounds))
                seen.add(label)
    return selected, not_found


def _read_rows(vcd_path: str, signals: Sequence[str]):
    if not signals:
        raise ValueError("signals must be a non-empty list")
    vcd = VCDVCD(vcd_path, only_sigs=False)
    stripped_to_raw = {_strip_end_prefix(s): s for s in vcd.signals}
    selected, not_found = _select_signals(sorted(stripped_to_raw), signals)
    step_times = _sample_times(vcd_path)
    if not step_times:
        raise ValueError("No steps found (no sampled timepoints)")
    rows = []
    for label, signal, bounds in selected:
        data = vcd[stripped_to_raw[signal]]
        if data.tv is None:
            raise ValueError(f"No data for signal: {signal}")
        width = int(data.size)
        times, values = _build_tv_index(data.tv)
        samples = [_normalize_bits(_value_at(times, values, t), width) for t in step_times]
        if bounds is not None:
            high, low = bounds
            declared = re.search(r"\[(\d+):(\d+)\]$", signal)
            left, right = map(int, declared.groups()) if declared else (width - 1, 0)
            indices = list(range(left, right + (1 if left <= right else -1), 1 if left <= right else -1))
            chosen = list(range(high, low + (1 if high <= low else -1), 1 if high <= low else -1))
            if any(bit not in indices for bit in chosen):
                raise ValueError(f"Slice out of range: {label}")
            positions = [indices.index(bit) for bit in chosen]
            samples = ["".join(bits[pos] for pos in positions) for bits in samples]
            width = len(positions)
        rows.append((label, width, samples))
    return step_times, rows, not_found


_X_HINT = (
    "X/Z bits are unconstrained formal-trace bits, not simulated hardware unknowns; "
    "do not infer zero or reuse a previous step's value."
)
_HEX_HINT = (
    "Mixed hex digits display X/Z as zero (x->0); this is display-only. "
    "Request <=8-bit slices, e.g. signal[7:0], to reveal those bits in binary."
)


def _trace_info(vcd_path: str) -> str:
    all_times = _extract_time_markers(vcd_path)
    step_times = _sample_times(vcd_path)
    kind = _trace_kind(vcd_path)
    signals = _load_vcd_signals(vcd_path)
    lines = [f"{kind}: {len(step_times)} logical steps, {len(signals)} signals", "Step Time Role"]
    lines.extend(f"{step} {timestamp} {_step_role(kind, step, len(step_times))}"
                 for step, timestamp in enumerate(step_times))
    lines.append(f"Terminal timestamp {all_times[-1]} closes the VCD; it is not a logical step.")
    if signals and step_times:
        _, rows, _ = _read_rows(vcd_path, signals)
        if any(any(bit in bits for bit in "xz") for _, _, samples in rows for bits in samples):
            lines.append(_X_HINT)
    return "\n".join(lines)


def _trace_table(vcd_path: str, signals: Sequence[str]) -> str:
    if len(signals) > 16:
        raise ValueError("trace_table accepts at most 16 requested signals")
    step_times, rows, not_found = _read_rows(vcd_path, signals)
    return _render_values(vcd_path, step_times, rows, not_found)


def _render_values(vcd_path, step_times, rows, not_found) -> str:
    lines = [f"found {len(rows)} signals", "Signal Bits " + " ".join(map(str, range(len(step_times))))]
    has_unknown = False
    zero_filled = False
    for name, width, samples in rows:
        formatted = []
        for bits in samples:
            has_unknown |= any(bit in bits for bit in "xz")
            value, filled = _format_value(bits)
            zero_filled |= filled
            formatted.append(value)
        lines.append(f"{name} {width} " + " ".join(formatted))
    for name in not_found:
        lines.append(f"{name} <SIGNAL NOT FOUND OR IRRELEVANT>")
    kind = _trace_kind(vcd_path)
    role = "assertion-failure step" if kind in ("CTI", "CEX") else "final logical step"
    lines.append(f"{kind}: step {len(step_times) - 1} is the {role}.")
    lines.append("Step timestamps: " + " ".join(f"{step}={t}" for step, t in enumerate(step_times)))
    lines.append("The trailing VCD timestamp is excluded; it is not a logical step.")
    if not_found:
        lines.append("<SIGNAL NOT FOUND OR IRRELEVANT> is not a zero value.")
    if has_unknown:
        lines.append(_X_HINT)
    if zero_filled:
        lines.append(_HEX_HINT)
    return "\n".join(lines)


mcp = MCPServer("vcd-tools")


@mcp.tool(
    name="trace_info",
    structured_output=False,
    description=(
        "Describe a model-checking CEX/CTI VCD as plain-text logical model-checking steps. "
        "Excludes the trailing VCD-only timestamp. The vcd_path must be an absolute path."
    ),
)
def trace_info(vcd_path: str) -> str:
    return _trace_info(vcd_path)


@mcp.tool(
    name="search_signals",
    structured_output=False,
    description=(
        "Search VCD signal names by regex. Returns a plain-text count and one name per line. "
        "Shows at most 50 matches. The vcd_path must be an absolute path."
    ),
)
def search_signals(vcd_path: str, pattern: str) -> str:
    regex = re.compile(pattern)
    matched = [s for s in _load_vcd_signals(vcd_path) if regex.search(s)]
    lines = [f"found {len(matched)} signals", *matched[:50]]
    if len(matched) > 50:
        lines.append(f"Too many signals matched ({len(matched)}), only showing first 50.")
    return "\n".join(lines)


@mcp.tool(
    name="trace_table",
    structured_output=False,
    description=(
        "Display up to 16 requested CEX/CTI signals as plain text: Signal Bits and "
        "one column per logical step. Exact, case-insensitive, slash variants and hierarchical "
        "suffix names are supported; suffixes expand to all matches. Display slices such as "
        "signal[7:0] are supported. Widths <=8 use binary; wider values use hex, with X/Z "
        "zero-filled in mixed hex digits and a hint when that happens. "
        "The vcd_path must be an absolute path."
    ),
)
def trace_table(vcd_path: str, signals: List[str]) -> str:
    return _trace_table(vcd_path, signals)


@mcp.tool(
    name="signal_values",
    structured_output=False,
    description=(
        "Return selected signal values in the same plain-text format as trace_table, "
        "without the 16-request limit. Supports display slices, e.g. signal[7:0]. "
        "Widths <=8 use binary; wider values use hex. Mixed hex digits zero-fill X/Z "
        "for display and include a hint. The vcd_path must be an absolute path."
    ),
)
def signal_values(vcd_path: str, signals: List[str]) -> str:
    # Preserve signal_values' unrestricted request count.
    step_times, rows, not_found = _read_rows(vcd_path, signals)
    return _render_values(vcd_path, step_times, rows, not_found)


if __name__ == "__main__":
    mcp.run()
