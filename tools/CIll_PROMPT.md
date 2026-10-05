I am trying to prove the assertions `o_*:` in current directory. Add helper
assertions inside the designated helper block. A useful helper states a real,
general fact about the design and cuts away unreachable states that make the
original assertion difficult to prove. Start from RTL relationships; use traces
when they help explain a proof failure.

I am using the `ric3 cill check` command that implements such a flow. It
produces two kinds of traces:

- **CEX (counterexample):** a reachable execution that violates an assertion.
	The assertion is wrong or insufficiently guarded. Fix it before continuing.
- **CTI (cex to induction):** a hard trace that should be unreachable, but the
	IC3 engine has difficulty proving that. The selected assertion holds in the
	first three steps and fails in the fourth. This does not establish reachability
	from reset; use the RTL to determine what could make the trace impossible.

`ric3 cill check` checks all assertions together, so several small, correct
helpers may support one another.

## Commands and normal loop

- `ric3 cill check`
	1. Looks for reachable CEXs. A CEX is written to `ric3proj/cill/cex.vcd`.
	2. Tries to prove every assertion. Non-proved assertions receive temporary numeric IDs.
	3. If a CTI already exists, checks whether the edited helper block excludes it.
	4. the command provides ABSOLUTE ZERO intermediate progress, and may take 10+ mins.
- `ric3 cill select <ID>` generates a four-step CTI for one currently
	non-proved assertion at `ric3proj/cill/cti.vcd`.
- `ric3 cill abort` discards the current CTI selection. Use it when the
	selected assertion was removed or you intentionally switch focus.

Recommended loop:
1. Run `ric3 cill check`, which may take >10min and report zero progress until finish.
2. If it reports a CEX, inspect `cex.vcd` and repair the incorrect helper.
3. If all assertions are proved, stop.
4. Write a batch of helpers that may aid the proof.
5. Generic helpers derived from RTL only provide quick help.
6. Investigating CTI helps dig hidden invariants static RTL analysis misses.
7. Return to step 1 and see how well your helpers fare.

Please note that this workflow is still in its infancy. When tooling or the
workflow leaves you confused, tell me promptly what happened, what is unclear,
and probably a concrete improvement that would help. Ex: For deep pipelines,
the three-transition CTI may omit relevant history; report when a longer trace
would help. The current tooling has no depth option.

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

## Writing useful helpers

Useful starting points include:
- For arithmetic, comparisons, multiply, and divide, connect decode and valid
	operand capture to the datapath result, register writeback, and retirement.
	Make widths, signedness, `x0`, and arithmetic corner cases explicit.
- For branches and jumps, reconstruct the immediate, decision, target, and link
	address from the operands. Account for target alignment and whether the
	sequential PC advances by two or four bytes.
- For loads and stores, distinguish the effective byte address from an aligned
	bus address, then relate byte lanes, masks, shifted data, and trap conditions.
- For compressed instructions, check the compressed field-to-register and
	immediate mapping as well as the operation performed after decoding.
- For variable-latency or pipelined instructions, record the request's operands,
	instruction, and destination and hold them until the matching completion or
	retirement; do not assume a fixed latency unless the RTL guarantees one.
- Edit between `/// Helper Assertion Begin` and `/// Helper Assertion End`.
- Generated files under `ric3proj/` except the specified CEX/CTI `.vcd` files
  are volatile temporaries.

Later I will show a complete, design-specific helper block for
branch-signed-greater-equal instruction. It demonstrates decode, immediate
construction, signed comparison, execute-to-fetch tracking, retirement
scoreboarding, PC update, writeback, alignment, and safe `$past` guards. Use it
as a syntax and pattern reference; do not copy its PicoRV32-specific claims
into another DUT without checking the RTL.

## Supported assertion style

The DUT is parsed by Yosys-Slang, not a full commercial assertion frontend.
Use immediate assertions in clocked procedural code:

- Avoid concurrent-SVA syntax such as `|->` and `##`.
- `$past(expr)` and `$signed(...)` are supported.
- Use nonblocking assignments for helper registers in clocked blocks.
- Submodule signals are referenced with `.` hierarchy.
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

# Reference: Full helper block for BGE instruction in PicoRV32
```systemverilog
/// Helper Assertion Begin
// Helper decode for the instruction under check (BGE).
wire h_is_bge = (rvfi_insn[1:0] == 2'b11) && (rvfi_insn[6:0] == 7'b1100011) && (rvfi_insn[14:12] == 3'b101);
wire h_dbg_is_bge = (dut.dbg_insn_opcode[1:0] == 2'b11) && (dut.dbg_insn_opcode[6:0] == 7'b1100011) && (dut.dbg_insn_opcode[14:12] == 3'b101);
// PicoRV32 FSM encodings (from picorv32.sv localparams).
localparam [7:0] H_CPU_STATE_TRAP = 8'h80;
localparam [7:0] H_CPU_STATE_FETCH = 8'h40;
localparam [7:0] H_CPU_STATE_LD_RS1 = 8'h20;
localparam [7:0] H_CPU_STATE_EXEC = 8'h08;

// BGE immediate and derived PC candidates.
// 32b sign-extension as a 2's-complement vector (addition is mod-2^32).
wire [31:0] h_bge_imm = {{19{rvfi_insn[31]}}, rvfi_insn[31], rvfi_insn[7], rvfi_insn[30:25], rvfi_insn[11:8], 1'b0};
wire [31:0] h_bge_pc_plus4 = rvfi_pc_rdata + 32'd4;
wire [31:0] h_bge_pc_plusimm = rvfi_pc_rdata + h_bge_imm;
// Same immediates/PC candidates but using the core's debug-retirement view.
wire [31:0] h_dbg_bge_imm = {{19{dut.dbg_insn_opcode[31]}}, dut.dbg_insn_opcode[31], dut.dbg_insn_opcode[7], dut.dbg_insn_opcode[30:25], dut.dbg_insn_opcode[11:8], 1'b0};
wire [31:0] h_dbg_bge_pc_plus4 = dut.dbg_insn_addr + 32'd4;
wire [31:0] h_dbg_bge_pc_plusimm = dut.dbg_insn_addr + h_dbg_bge_imm;

// Track the exec->fetch boundary for BGE so we can assert the core PC update is consistent.
reg h_prev_exec_bge;
reg h_expect_pc_update;
reg [31:0] h_expect_pc_update_pc;

// Scoreboard: remember the architecturally-relevant BGE inputs/decision from EXEC
// until the instruction retires (rvfi_valid).
reg h_bge_inflight;
reg [31:0] h_bge_pc_rdata;
reg [31:0] h_bge_imm_hold;
reg [31:0] h_bge_rs1_hold;
reg [31:0] h_bge_rs2_hold;
reg h_bge_taken_hold;

// PicoRV32 with compressed ISA must keep PC halfword-aligned (bit0==0).
always @(posedge clock) begin
	// Record when we are in the first FETCH cycle after executing a BGE.
	// In that cycle, reg_pc is updated at the clock edge to dut.next_pc.
	if (reset) begin
		h_prev_exec_bge <= 0;
		h_expect_pc_update <= 0;
		h_expect_pc_update_pc <= 0;
		h_bge_inflight <= 0;
		h_bge_pc_rdata <= 0;
		h_bge_imm_hold <= 0;
		h_bge_rs1_hold <= 0;
		h_bge_rs2_hold <= 0;
		h_bge_taken_hold <= 0;
	end else begin
		h_prev_exec_bge <= (dut.cpu_state == H_CPU_STATE_EXEC) && h_dbg_is_bge;
		h_expect_pc_update <= (dut.cpu_state == H_CPU_STATE_FETCH) && h_prev_exec_bge;
		h_expect_pc_update_pc <= dut.next_pc;

		// Capture the BGE operands/imm/decision during EXEC and hold until retirement.
		if (dut.cpu_state == H_CPU_STATE_EXEC && h_dbg_is_bge) begin
			h_bge_inflight <= 1'b1;
			h_bge_pc_rdata <= dut.reg_pc;
			h_bge_imm_hold <= h_dbg_bge_imm;
			h_bge_rs1_hold <= dut.dbg_rs1val;
			h_bge_rs2_hold <= dut.dbg_rs2val;
			h_bge_taken_hold <= ($signed(dut.dbg_rs1val) >= $signed(dut.dbg_rs2val));
		end
		if (rvfi_valid[0] && h_is_bge) begin
			h_bge_inflight <= 1'b0;
		end
	end

	if (!reset && h_expect_pc_update) begin
		dbg_bge_pc_update: assert(dut.reg_pc == h_expect_pc_update_pc);
	end

	if (!reset) begin
		// IRQ is disabled in this configuration; the debug IRQ plumbing must stay inactive.
		irq_state_zero: assert(dut.irq_state == 2'b00);
		no_dbg_irq_call: assert(dut.dbg_irq_call == 1'b0);

		// dbg_insn_addr tracks the current instruction address while the core is executing it.
		if (dut.cpu_state != H_CPU_STATE_FETCH && dut.cpu_state != H_CPU_STATE_TRAP) begin
			dbg_addr_matches_pc: assert(dut.dbg_insn_addr == dut.reg_pc);
			// reg_next_pc is the sequential next PC for the current instruction (2B for C, 4B for normal).
			if (dut.latched_compr)
				reg_next_pc_compr: assert(dut.reg_next_pc == dut.reg_pc + 32'd2);
			else
				reg_next_pc_uncompr: assert(dut.reg_next_pc == dut.reg_pc + 32'd4);
		end

		// At the instruction boundary where the next instruction is launched, dbg_insn_addr/opcode
		// refer to the retiring instruction in the *current* cycle, while reg_pc is updated at
		// the clock edge. Therefore check the new reg_pc value one cycle later.
		if (!reset && $past(!reset) && $past(dut.dbg_valid_insn && dut.launch_next_insn && h_dbg_is_bge)) begin
			// dbg_insn_addr is updated from next_pc when an instruction is launched.
			dbg_bge_pc_wdata_oneof: assert(dut.dbg_insn_addr == $past(dut.next_pc));
		end

		// A BGE cannot retire unless we have previously observed it in EXEC (scoreboard hit).
		if (!reset && dut.dbg_valid_insn && dut.launch_next_insn && h_dbg_is_bge) begin
			bge_inflight_pre_retire: assert(h_bge_inflight);
		end

		// Next-PC semantics for the retiring BGE (same cycle as launch_next_insn).
		if (!reset && h_bge_inflight && dut.dbg_valid_insn && dut.launch_next_insn && h_dbg_is_bge) begin
			bge_operands_valid_at_retire: assert(dut.dbg_rs1val_valid && dut.dbg_rs2val_valid);
			bge_next_pc_oneof: assert((dut.next_pc == h_dbg_bge_pc_plus4) || (dut.next_pc == h_dbg_bge_pc_plusimm));
			bge_next_pc_matches_spec: assert(dut.next_pc == (($signed(dut.dbg_rs1val) >= $signed(dut.dbg_rs2val)) ? h_dbg_bge_pc_plusimm : h_dbg_bge_pc_plus4));
		end

		// BGE semantics inside the core datapath: operands and immediate must line up with
		// what will be reported via RVFI/debug signals.
		if (dut.cpu_state == H_CPU_STATE_EXEC && h_dbg_is_bge) begin
			dbg_bge_not_compressed: assert(!dut.latched_compr);
			dbg_bge_decoded_imm: assert(dut.decoded_imm == h_dbg_bge_imm);

			// BGE reads both source registers; the core should have captured them and
			// the ALU compare must be using the same values.
			dbg_bge_rs1_valid: assert(dut.dbg_rs1val_valid);
			dbg_bge_rs2_valid: assert(dut.dbg_rs2val_valid);
			dbg_bge_rs1_match: assert(dut.reg_op1 == dut.dbg_rs1val);
			dbg_bge_rs2_match: assert(dut.reg_op2 == dut.dbg_rs2val);
			dbg_bge_cond_match: assert(dut.alu_out_0 == ($signed(dut.dbg_rs1val) >= $signed(dut.dbg_rs2val)));
		end

		// One cycle after executing BGE, the core enters FETCH with the branch outcome latched.
		// At this point reg_pc is still the BGE PC; reg_next_pc and reg_out must already hold
		// PC+4 and PC+imm respectively.
		if ($past(!reset) && dut.cpu_state == H_CPU_STATE_FETCH && $past(dut.cpu_state == H_CPU_STATE_EXEC && h_dbg_is_bge)) begin
			dbg_bge_fetch_dbg_addr_match: assert(dut.dbg_insn_addr == dut.reg_pc);
			dbg_bge_latched_branch: assert(dut.latched_branch == $past(dut.alu_out_0));
			dbg_bge_latched_store: assert(dut.latched_store == $past(dut.alu_out_0));
			dbg_bge_fetch_reg_next_pc: assert(dut.reg_next_pc == dut.reg_pc + 32'd4);
			dbg_bge_fetch_reg_out: assert(dut.reg_out == dut.reg_pc + h_dbg_bge_imm);
		end

		pc_aligned_core: assert(dut.reg_pc[0] == 1'b0);
		pc_aligned_core_next: assert(dut.reg_next_pc[0] == 1'b0);
		if (rvfi_valid[0]) begin
			pc_aligned_rvfi_r: assert(rvfi_pc_rdata[0] == 1'b0);
			pc_aligned_rvfi_w: assert(rvfi_pc_wdata[0] == 1'b0);

			// RVFI captures the retiring instruction from the debug interface one cycle earlier.
			if ($past(!reset)) begin
				rvfi_insn_matches_dbg: assert(rvfi_insn == $past(dut.dbg_insn_opcode));
				rvfi_pc_rdata_matches_dbg: assert(rvfi_pc_rdata == $past(dut.dbg_insn_addr));
			end
		end
	end

	if (!reset && rvfi_valid[0] && h_is_bge) begin
		// The retiring BGE must correspond to a previously-executed BGE (scoreboard hit).
		bge_inflight_hit: assert(h_bge_inflight);
		bge_pc_rdata_hold_match: assert(rvfi_pc_rdata == h_bge_pc_rdata);
		bge_rs1_hold_match: assert(rvfi_rs1_rdata == h_bge_rs1_hold);
		bge_rs2_hold_match: assert(rvfi_rs2_rdata == h_bge_rs2_hold);
		bge_taken_match: assert(($signed(rvfi_rs1_rdata) >= $signed(rvfi_rs2_rdata)) == h_bge_taken_hold);

		// During a BGE retirement the core is already executing the *next* instruction,
		// so dut.reg_pc must match the reported PC writeback.
		bge_pc_wdata_is_core_pc: assert(rvfi_pc_wdata == dut.reg_pc);
		if ($past(!reset)) begin
			// Operand values reported via RVFI must match what the core captured for the retiring insn.
			bge_rs1_matches_dbg: assert(rvfi_rs1_rdata == $past(dut.dbg_rs1val));
			bge_rs2_matches_dbg: assert(rvfi_rs2_rdata == $past(dut.dbg_rs2val));
		end

		// If the instruction decodes as BGE, it must not be reported as a trap/halt.
		no_trap: assert(!rvfi_trap[0]);
		no_halt: assert(!rvfi_halt[0]);

		// BGE has no architectural register writeback.
		rd_addr_zero: assert(rvfi_rd_addr[4:0] == 5'd0);
		rd_wdata_zero: assert(rvfi_rd_wdata == 0);

		// For 32-bit branches, RVFI addresses must match the instruction fields.
		rs1_addr_match: assert((rvfi_rs1_addr[4:0] == rvfi_insn[19:15]));
		rs2_addr_match: assert((rvfi_rs2_addr[4:0] == rvfi_insn[24:20]));

		// If a source register is x0 then the captured value must be zero.
		rs1_x0_val: assert((rvfi_insn[19:15] != 5'd0) || (rvfi_rs1_rdata == 0));
		rs2_x0_val: assert((rvfi_insn[24:20] != 5'd0) || (rvfi_rs2_rdata == 0));

		// Structural lemma: BGE can only jump to PC+4 or PC+imm.
		pc_wdata_oneof: assert((rvfi_pc_wdata == h_bge_pc_plus4) || (rvfi_pc_wdata == h_bge_pc_plusimm));
		spec_pc_oneof: assert((chk.spec_pc_wdata == h_bge_pc_plus4) || (chk.spec_pc_wdata == h_bge_pc_plusimm));
	end
end
/// Helper Assertion End
```

You are in the `serv` design/check directory. RTL is in `./rtl` while individual checks are in separate subdirs.
`ric3` must be launched in the corresponding subdir; you may launch at most 4 `ric3 cill check` instances in parallel :D
Analyze the design, choose a check you think is easy, and start.  
<!-- vim: set ts=2 sw=2 sts=2 noet: -->
