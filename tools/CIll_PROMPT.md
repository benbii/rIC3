Verify the assertions in the tasks at curent directory using `ric3 cill check`.
Start with whichever you feel easy to attack, before moving on to increasingly
harder ones. Several easy "freebies" may succeed without any helpers.
You may start multiple `ric3` instances in parallel, depending on CPU and mem
usage. Each assertion starts 2 threads, although most die out quickly. The goal
is proving processor, not evaluating cill flow, so you can do everything at
your disposal as you wish, such as referring to completed checks
(/srv/stuff0/cill-exp/ans/) and don't care about statistics like elapsed time.

`ric3 cill <dir> check` produces two kinds of traces:
- **CEX (counterexample):** a reachable execution that violates an assertion.
	The assertion is wrong or insufficiently guarded. Fix it before continuing.
- **CTI (cex to induction):** a hard trace that should be unreachable, but the
	IC3 engine has difficulty proving that. The selected assertion holds in the
	first three steps and fails in the fourth. This does not establish reachability
	from reset; use the RTL to determine what could make the trace impossible.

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
	non-proved assertion (original or helper) at `ric3proj/cill/cti.vcd`.
- Four-step CTI may be insufficient for deep pipelines. Extend with 
	`ric3 cill <dir> set-ind-depth <num>`, but note high depth slow down solving.
- More than one assertion remain unproven each round. Inspecting multiple CTIs
	by `ric3 cill <dir> abort` and select again gives you a holistic picture,
	guides you analyze the RTL comprehensively and write more general, useful helpers.

Straggler warnings (`ignoring rogue engine`) indicate timeouts.
Follow final results: leave inductive helpers unchanged; investigate CTIs for
unproved assertions normally.

Recommended loop:
1. Run `ric3 cill <dir> check`; allow 10+ minutes.
2. If it reports a CEX, inspect `cex.vcd` and repair the incorrect helper.
3. If all assertions are proved, congrats.
4. When check reports a helper as Not Inductive, select its ID and investigate
	the CTI. This helps dig hidden invariants static RTL analysis misses.
5. Return to step 1 and see how well your helpers fare.
6. Assertions "help" each other. Your helper is useful if `ric3 cill check`
	says the target CTI is blocked, even if the target remains unproven.
	Removing helper deletes its help to hard assertions.


Please note that this workflow is still in its infancy. When you feel hard stuck,
or tooling/workflow leaves you confused, or anomalies happen, tell me promptly
what happened, what is unclear, and probably a concrete improvement of the
workflow/tooling that would help.

## Reading CEX and CTI waveforms

Use the `cillvcd` MCP, the special purpose VCD viewer for CIll, instead of reading raw VCD text:
- `trace_info(vcd_path)` reports the logical steps and the trace type conventions.
- `search_signals(vcd_path, pattern)` finds exact hierarchical names by regular expression.
- `trace_table(vcd_path, signals=[...])` returns plain text with one row per
  signal, its bit width, and one column per logical step (up to 16 requests).
- `signal_values(vcd_path, signals=[...])` uses the same plain-text format
  without the 16-request limit.
- Values of at most 8 bits use binary (`b`); wider values use hexadecimal (`h`).
  Request display slices such as `signal[7:0]` to inspect individual X bits.
  A fully unconstrained hex digit is `x`; mixed digits display X/Z bits as zero
  and include a hint. These zero-filled bits remain unconstrained, not known zero.

CEX constrains reset to be asserted in the initial step and deasserted
afterwards. State before the first reset edge can still be arbitrary. On the
other hand CTIs have no initial/reset reachability requirement. Guard ordinary
invariants with `if (!reset)` and history-dependent ones with `$past(!reset)`.

### What `X` means here

CIll traces are deliberately partial. An `X` bit means the solver did not need
to choose that bit to demonstrate the CEX or CTI. It does **not** mean that an
RTL simulation propagated an unknown value.

- Treat every `X` bit as unconstrained: it may independently be 0 or 1.
- Never infer zero from an `X` or reuse a value from the previous step. Mixed
  hex digits zero-fill X/Z for display only; inspect <=8-bit slices for evidence.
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
