I am trying to prove the assertions `o_*:` in current directory using `ric3 cill check`.
Add helper assertions inside the designated helper block. A useful helper states a real,
general fact about the design and cuts away unreachable states that make the
original assertion difficult to prove. `ric3 cill` produces two kinds of traces:

- **CEX (counterexample):** a reachable execution that violates an assertion.
	The assertion is wrong or insufficiently guarded. Fix it before continuing.
- **CTI (cex to induction):** a hard trace that should be unreachable, but the
	IC3 engine has difficulty proving that. The selected assertion holds in the
	first three steps and fails in the fourth. This does not establish reachability
	from reset; use the RTL to determine what could make the trace impossible.

`ric3 cill check` checks all assertions together, so several small, correct
helpers may support one another.

You are in the `ridecore` design/check directory. RTL is in `./common` while
individual checks are in separate subdirs. You may launch 2 `ric3 cill <dir>
check/select` instances in parallel, probably for ch0 and ch1 of a check :D
Start from checks you feel are the easiest, before moving on to harder ones.

## Commands and normal loop

- `ric3 cill <dir> check`
	0. Works in current dir if `<dir>` is missing
	1. Looks for reachable CEXs. A CEX is written to `ric3proj/cill/cex.vcd`.
	2. Tries to prove every assertion. Non-proved assertions receive temporary numeric IDs.
	3. If a CTI already exists, checks whether the edited helper block excludes it.
	4. May take 10+ minutes. Although periodic worker progress is logged, prefer
		 **not** poll it frequently and wait till it finishes. Frequent polling
		 provide no additional information.
- `ric3 cill <dir> select <ID>` generates a four-step CTI for one currently
	non-proved assertion at `ric3proj/cill/cti.vcd`.
- `ric3 cill <dir> abort` discards the current CTI selection. Use it when the
	selected assertion was removed or you intentionally switch focus.

Straggler warnings (`ignoring rogue engine`) indicate timeouts, not CEXs.
Follow final results: leave inductive helpers unchanged; investigate CTIs for
unproved assertions normally.

Recommended loop:
1. Run `ric3 cill <dir> check`; allow 10+ minutes.
2. If it reports a CEX, inspect `cex.vcd` and repair the incorrect helper.
3. If all assertions are proved, stop.
4. Investigating CTI helps dig hidden invariants static RTL analysis misses.
5. Return to step 1 and see how well your helpers fare.
6. Assertions "help" each other. Your helper is useful if `ric3 cill check`
	says the target CTI is blocked, even if the target remains unproven.
	Removing helper deletes its help to hard assertions.
7. Try not produce random useless, distractive log/json/... files that clobber
	context and contribute nothing to the proof flow. The flow is usually
	unattended so nobody reads your fancy "notes and documentations".

Please note that this workflow is still in its infancy. When tooling or the
workflow leaves you confused, or anomalies happen, tell me promptly what happened,
what is unclear, and probably a concrete improvement that would help. 
Ex: For deep pipelines, the three-transition CTI may omit relevant history. The
current tooling has no depth option.

## Reading CEX and CTI waveforms

Use the `cillvcd` MCP, the special purpose VCD viewer for CIll, instead of reading raw VCD text:
- `trace_info(vcd_path)` reports the logical steps and the trace type conventions.
- `search_signals(vcd_path, pattern)` finds exact hierarchical names by regular expression.
- `trace_table(vcd_path, signals=[...])` displays selected signals with one
  row per logical step. This is usually the most useful query.
- `signal_values(vcd_path, signals=[...])` returns the same values as a
  compact JSON object when a table is inconvenient.

CEX constrains reset to be asserted in the initial step and deasserted
afterwards. State before the first reset edge can still be arbitrary. On the
other hand CTIs have no initial/reset reachability requirement. Guard ordinary
invariants with `if (!reset)` and history-dependent ones with `$past(!reset)`.

### What `X` means here

CIll traces are deliberately partial. An `X` bit means the solver did not need
to choose that bit to demonstrate the CEX or CTI. It does **not** mean that an
RTL simulation propagated an unknown value.

- Treat every `X` bit as unconstrained: it may independently be 0 or 1.
- Never silently replace `X` with zero or reuse a value from the previous step.
- A known bit is evidence about this trace; an `X` bit is not.
- A helper may mention a signal that is `X`, but only when the RTL itself
	justifies the helper. The trace alone provides no evidence for that bit.
- Values in a new trace are independent of older traces. Reinspect them.

The VCD contains one trailing timestamp used only to close the file. The MCP
tools hide it; it is not another design step.

## Supported assertion style

The DUT is parsed by Yosys-Slang, not a full commercial assertion frontend.
Use immediate assertions in clocked procedural code:

- Avoid concurrent-SVA syntax such as `|->` and `##`.
- `$past(expr)` and `$signed(...)` are supported.
- Use nonblocking assignments for helper registers in clocked blocks.
- Submodule signals are referenced with `.` hierarchy.
- Edit between `/// Helper Assertion Begin` and `/// Helper Assertion End`
- SystemVerilog has no built-in quantifier. A symbolic index is often cheaper
	than generating one assertion per array element:

```systemverilog
wire [$clog2(W)-1:0] h_any_index;
always @(posedge clock) begin
	if (!reset)
		h_array_entry_valid: assert(array[h_any_index] > 0);
end
```
Use this when the index is genuinely unconstrained and in range.
<!-- vim: set ts=2 sw=2 sts=2 noet: -->
