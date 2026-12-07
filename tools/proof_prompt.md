Help me prove the verification tasks in `./clean/nut/rv32im`, using this
workflow that combines theorem proving and model checking. The key idea is IC3
(SAT under the hood), SMT and theorem proving all have their respective strengthes,
and I provide a framework to piece them together into an end-to-end proof.  
Copy the clean task harnesses to scratch, and for each task do the following
four steps. All executables are already in PATH.  
The workflow is still in its infancy. When you feel hard stuck, or
tooling/workflow leaves you confused, or anomalies happen, tell me promptly
what happened, what is unclear, and probably feedback of the workflow/tooling.

# Cut the IC3/SAT unfriendly components

Run `btor-mctp-driver compile ric3.toml` in the scratch case. This emits `full.btor2`
including current helpers and target assertions. `[modeling].keep_arrays` in
the task config preserves large memories as native arrays in this BTOR.

IC3 excels at generic datapath reasoning, and is the primary engine at play.
However some modules cripple it. Large memory cells bloat CNF variable counts
and stagnate IC3 prgress significantly, and large, structured logic components
like multiplication division unit dense CNF clauses. Keeping MDU, caches and
lookup tables outside the BTOR handed over IC3 is strongly advised, although
ultimately you decide what else to cut based on current proof progress and
estimated savings on CNF var/clauses.

Pass each cut array by symbol to `btor-mctp-driver cut full.btor2 cut.btor2
<signals...>`. Reads on cut arrays become symbolic inputs in the cut BTOR.

# Run `ric3 local-proof cut.btor2` and refine helpers

Our customized BMC, IC3 and K-induction powers on iterative proposal and
refinement of *helper assertions*. During IC3, assertions help each other, and
when they fail, what they did establish are collected into K-induction.
Counterexamples to this strengthened k-induction provide targeted feedbacks on
what the current helper assertions are missing. Investigate the CTIs guides
you analyze the RTL parts that matter comprehensively and write more general,
useful helpers.

## Refine according to the failure

`ric3proj/local-proof/cex.vcd` trace a failing assertion through reset:
- most likely your helper(s) are reachable. Correct reachable ones.
- If target assertion(s) are reached, check if traces depend on freedom introduced by cuts.
  * If so, find the smallest condition on that interface that excludes the
    trace and prove it using other mechanisms, not IC3. See below.
  * NEVER restore large arrays like branch tables back to IC3!
- Fix the fixture and/or RTL when CEX is genuinely reachable. Fixtures are my
  code so just modify them; retain a patch/diff for RTL changes.

traces under `ric3proj/local-proof/cti/` are counterexamples to
k-induction (CTIs). *IC3/k-ind times out on the respective assertions and
cannot decide whether the trace is reachable from reset or not.* Find
high-level RTL fact(s) that rule out CTIs and write them as helper assertions.

**Omnious signs.** Rogue IC3 warnings indicate hard-stuck IC3 instances that
makde zero progress in minutes. Too much stragglers indicate the BTOR being
solved is too hard for IC3 (one or two should not hurt). More devastating are
k-induction timeouts, which nullify our very feedback mechanism. Even one is
a red flag and you might consider cut more logic away.

You have to recompile whenever a helper or harness code changes. Apply the cuts
again against the new full model and check the identities of any numeric code IDs.
Iterate until `ric3` shows `PROVED` (on the cut BTOR that is).

`--depth N` argument changes `k` in k-induction  (default 2).

# Prove the obligations introduced by the cut

For an assertion needs expensive arithmetic, expose the surrogate condition as
a named `(* keep *)` wire in `helpers.svh` so it survives compilation. In the
cut, point the corresponding `bad` record to that condition under the same
unique assertion label. In `local/Design.lean`, prove `Btor.Case.assertions_agree`
to recover the original assertion on full runs from cut safety. The multiply
and divide cases check transport of a sampled hardware result through writeback
in rIC3 and connect it to the original ISA expression in Lean. Tie the
arithmetic proof to the compiled hardware and the operands on the retirement
record. [Divider sampling](ans/nut/rv64imc/insn/div/helpers.svh)
[Divider writeback proof](ans/nut/rv64imc/insn/div/local/Retirement.lean)

For an over abstracted free value needing a constraint, compile a one-bit
predicate in the full model, add it to the cut with `cut --require <signal>`,
and prove `Btor.Case.constraints_agree` in `local/Constraints.lean`. The proof
must establish the predicate on every full-model run. [Liveness constraint
proof](ans/nut/rv64imc/others/liveness/local/Constraints.lean) tracks a prefix
of BTB entries with even targets and proves the alignment condition for reads
within that prefix using the native array update.

Cut boundaries and auxiliary proofs can, but not necessarily, vary case by case.
Theorems reuse well across tasks in a same chip (even under different configs
unlike IC3 helpers) :D

# Certify and archive

After rIC3 reports `PROVED` for every assertion, run `btor-mctp-driver certify
scratch/full.btor scratch/cut.btor <recipe-out-dir> scratch/local/`. Pass full
to cut BTOR in uncut proofs. The script reruns `local/*.smt2` with Bitwuzla and
requires the full BTOR's SHA256 in their first lines. CaDiCaL generates LRAT
for IC3 inductive invariants. Lean verifies the LRAT, combines local theorems
and corresponds cut and full BTOR, proving all bads in full BTOR unreachable.
Once certified, save:

```text
ans/<chip>/<variant>/<category>/<task>/ (ex. ans/nut/rv64imc/insn/add/)
  full.btor2 # BTOR compiled by Yosys with the saved helpers
  cut.btor2 # exact model given to ric3
  witness.btor2 # BTOR with the imported invariant's extra gates
  candidate.json # induction candidate in the driver's replay format
  local/ # case-local Lean sources and SMT obligations checked on replay
  helpers.svh
clean/<chip>/<variant>/<category>/<task>/
  ric3.toml # if the scratch file changed, say by preserving more arrays
  tb.sv ... # if you made fixes to the test fixture
```

(there is a `replay` command for quick reproduction using the above archived
contents; proof agents can skip it)

## Operational Instructions

As a starting point on the server rig you can start 6 `ric3` instances and an
unlimited number of CaDiCaL (single threaded) and Lean (usually bottlenecked by
a sequential job). Each assertion starts 2 threads in `ric3`, although most die
quickly, so adjust dynaimcally. `ric3` IC3 time budget is `60+6*nr_assertion`
seconds and full run may reach 2x that time so wait patiently.

Proving the processor is our goal and you are supposed to use everything at
your disposal, even as far as "cheating" like referring to completed campaigns.
Do remember, for IC3 even configs of a same processor are vastly different and
helpers do not migrate cleanly and you better start fresh. You have freedom
here, but exercise it effectively and responsibly.

<!-- vim: set ts=2 sw=2 sts=2 noet: -->
