import WordModel
import WordReplay
import BtorGateSound
import Lean.Data.RArray

namespace Hybrid.Btor

open Lean Std.Sat Std.Sat.AIG Std.Tactic.BVDecide

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

private def packedValue (x : Nat) : BVExpr.PackedBitVec := ⟨BitVec.ofNat x x⟩

private theorem packed_exact (x : Nat) : (packedValue x).bv.toNat = x :=
  Nat.mod_eq_of_lt Nat.lt_two_pow_self

/-- A window assignment shares each BTOR2 node value across all clauses. -/
def Model.assignment (m : Model) (v : Values) (start span : Nat) : BVExpr.Assignment :=
  let stride := m.entries.size + 1
  let values : Fin ((span+1)*stride) → BVExpr.PackedBitVec := fun i =>
    packedValue (v (start+i.val/stride) (i.val%stride))
  RArray.ofFn values (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem Model.eval_word {m : Model} {v : Values} {start span t id width : Nat}
    (time : t ≤ span) (bound : id < m.entries.size + 1) :
    (m.word t id width).eval (m.assignment v start span) = BitVec.ofNat width (v (start+t) id) := by
  let stride := m.entries.size + 1
  have ord : t*stride+id < (span+1)*stride := calc
    _ < (t+1)*stride := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right stride (by omega)
  have timeSlot : (t*stride+id)/stride = t := by
    rw [Nat.mul_comm t, Nat.mul_add_div (by dsimp [stride]; omega), Nat.div_eq_of_lt bound, Nat.add_zero]
  have wireSlot : (t*stride+id)%stride = id := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt bound]
  apply BitVec.eq_of_toNat_eq
  change ((BVExpr.var (t*stride+id) : BVExpr width).eval (m.assignment v start span)).toNat = _
  rw [BVExpr.eval_var]
  change (((RArray.ofFn (fun (i : Fin ((span+1)*stride)) =>
    packedValue (v (start+i.val/stride) (i.val%stride))) _).get (⟨t*stride+id, ord⟩ : Fin _)).bv.truncate width).toNat = _
  rw [RArray.get_ofFn]
  simp [timeSlot, wireSlot, packed_exact, BitVec.truncate, BitVec.toNat_setWidth]

private theorem Model.validRef_iff {m : Model} {r : Ref} :
    m.validRef r = true ↔ ∃ n, m.entries[r.id]? = some (.node n) ∧ n.width = r.width := by
  unfold Model.validRef Model.widthOf
  cases h : m.entries[r.id]? with
  | none => simp
  | some e => cases e <;> simp

theorem Model.eval_word_nat {m : Model} {v : Values} {start span t id width : Nat}
    (run : m.WordTrace v) (time : t ≤ span) (ok : m.validRef ⟨id,width,false⟩ = true) :
    ((m.word t id width).eval (m.assignment v start span)).toNat = v (start+t) id := by
  obtain ⟨n, loc, h⟩ := Model.validRef_iff.mp ok
  have position : id < m.entries.size := (Array.getElem?_eq_some_iff.mp loc).1
  rw [m.eval_word time (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  simpa only [h] using (run.node _ _ _ loc).1

theorem Model.eval_ref_nat {m : Model} {v : Values} {start span t : Nat} {r : Ref}
    (run : m.WordTrace v) (time : t ≤ span) (ok : m.validRef r = true) :
    ((m.readWord t r).eval (m.assignment v start span)).toNat = r.read (v (start+t) r.id) := by
  have raw := m.eval_word_nat (start := start) run time (by simpa [Model.validRef] using ok)
  unfold Model.readWord Ref.read
  split <;> simp [raw]

theorem conj_eval {a : BVExpr.Assignment} (fs : List Formula) :
    (conj fs).eval a = true ↔ ∀ f ∈ fs, f.eval a = true := by
  fun_induction conj fs
  case case1 => simp [conj]
  case case2 => simp [conj]
  case case3 x xs midpoint take drop =>
    rw [eval_both, Bool.and_eq_true, take, drop]
    constructor
    · intro ⟨left, right⟩ f mem
      have splitMem : f ∈ xs.take midpoint ++ xs.drop midpoint := by
        rw [List.take_append_drop]
        exact mem
      exact (List.mem_append.mp splitMem).elim (left f) (right f)
    · intro all
      exact ⟨fun _ h => all _ (List.mem_of_mem_take h), fun _ h => all _ (List.mem_of_mem_drop h)⟩

private theorem mapM_success {xs : List α} {f : α → Option β} {ys : List β}
    (ok : xs.mapM f = some ys) :
    (∀ x ∈ xs, ∃ y, f x = some y) ∧ (∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = some y) := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at ok
    obtain ⟨y, hy, zs, hzs, rfl⟩ := ok
    obtain ⟨values, mem⟩ := ih hzs
    constructor
    · intro z zm
      rcases List.mem_cons.mp zm with rfl | later
      · exact ⟨y, hy⟩
      · exact values z later
    · intro z
      simp [List.mem_cons, mem, hy, eq_comm, or_and_right, exists_or]

theorem conj_map_eval {xs : List α} {make : α → Option Formula} {fs : List Formula}
    {a : BVExpr.Assignment} (ok : xs.mapM make = some fs) :
    (conj fs).eval a = true ↔ ∀ x ∈ xs, ∀ f, make x = some f → f.eval a = true := by
  rw [conj_eval]
  constructor
  · intro all x mem f eq
    exact all f ((mapM_success ok).2 f |>.mpr ⟨x, mem, eq⟩)
  · intro all f mem
    obtain ⟨x, there, eq⟩ := ((mapM_success ok).2 f).mp mem
    exact all x there f eq

private theorem row_loc {m : Model} {id : Nat} {n : Node} (mem : (id,n) ∈ m.rows) :
    m.entries[id]? = some (.node n) := by
  obtain ⟨⟨e,i⟩, ix, pick⟩ := List.mem_filterMap.mp mem
  cases e with
  | other | sort => simp at pick
  | node data =>
    simp at pick
    obtain ⟨rfl,rfl⟩ := pick
    simpa using List.mk_mem_zipIdx_iff_getElem?.mp ix

private theorem reg_loc {m : Model} {id : Nat} {r : Register} (mem : (id,r) ∈ m.stateRows) :
    m.regAt id = some r := by
  obtain ⟨⟨i,n⟩, _, map⟩ := List.mem_filterMap.mp mem
  cases record : m.regAt i with
  | none => simp [record] at map
  | some reg =>
    simp [record] at map
    obtain ⟨rfl,rfl⟩ := map
    exact record

private theorem not_true_iff (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> simp

theorem value_formula_eval {m : Model} {v : Values} {start span t r x f}
    (run : m.WordTrace v) (time : t ≤ span)
    (built : m.valueFormula t r x = some f) :
    f.eval (m.assignment v start span) = true ↔ r.read (v (start+t) r.id) = x := by
  unfold Model.valueFormula at built
  split at built <;> try contradiction
  rename_i check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨valid,lt⟩ := check
  cases built
  rw [eval_eqWord, beq_iff_eq, BitVec.toNat_eq, m.eval_ref_nat run time valid,
    eval_wordConst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

private theorem row_formula_eval {m : Model} {v : Values} {start span t id n f}
    (run : m.WordTrace v) (time : t ≤ span) (loc : m.entries[id]? = some (.node n))
    (built : m.rowFormula t (id,n) = some f) :
    f.eval (m.assignment v start span) = true := by
  unfold Model.rowFormula at built
  dsimp only at built
  split at built <;> try contradiction
  rename_i shape
  have check : n.formula (m.word t id n.width) (m.readWord t) = some f := built
  have bounds : m.validRef ⟨id,n.width,false⟩ = true :=
    Model.validRef_iff.mpr ⟨n, loc, rfl⟩
  apply n.formula_sound _ _ _ _ _ check (run.node _ _ _ loc).2 (m.eval_word_nat run time bounds)
  intro r mem
  exact m.eval_ref_nat run time (List.all_eq_true.mp shape r mem)

private theorem next_formula_eval {m : Model} {v : Values} {start span t id r f}
    (run : m.WordTrace v) (time : t+1 ≤ span) (loc : m.regAt id = some r)
    (built : m.nextFormula t (id,r) = some f) :
    f.eval (m.assignment v start span) = true := by
  unfold Model.nextFormula at built
  cases edge : r.next with
  | none => simp [edge] at built; simp [← built]
  | some n =>
    simp only [edge] at built
    split at built
    next widths =>
      split at built <;> try contradiction
      rename_i check
      simp only [Bool.and_eq_true] at check
      obtain ⟨readOK,writeOK⟩ := check
      cases built
      rw [eval_eqWord, beq_iff_eq, BitVec.toNat_eq, m.eval_word_nat run time writeOK,
        eval_retag, m.eval_ref_nat run (by omega) readOK, ← Nat.add_assoc]
      exact run.nextValue _ _ _ _ loc edge
    next => contradiction

def SourceBit.holds (b : SourceBit) (value : Nat → Nat) : Prop :=
  (value b.id).testBit b.bit != b.inverted

def Candidate.HoldsAt (c : Candidate) (v : Values) (t : Nat) : Prop :=
  ∀ cube ∈ c.cubes, ¬ (∀ b ∈ cube, b.holds (v t))

theorem logic_eval {m : Model} {v : Values} {start span t f}
    (run : m.Runs v) (time : t ≤ span) (built : m.logic t = some f) :
    f.eval (m.assignment v start span) = true := by
  unfold Model.logic at built
  cases rows : m.rows.mapM (m.rowFormula t) with
  | none => simp [rows] at built
  | some values =>
    cases constr : m.allowedFormulas t with
    | none => simp [rows, constr] at built
    | some legal =>
      simp [rows, constr] at built
      subst f
      rw [conj_eval]
      intro f mem
      rcases List.mem_append.mp mem with h | h
      · exact (conj_eval _).mp ((conj_map_eval rows).mpr
          (fun (id,n) mem f encoded => row_formula_eval run.trace time (row_loc mem) encoded)) f h
      · exact (conj_eval _).mp ((conj_map_eval (show _ = some legal from constr)).mpr fun r mem f encoded =>
          (value_formula_eval run.trace time encoded).mpr (run.allowed _ r mem)) f h

theorem step_eval {m : Model} {v : Values} {start span t f}
    (run : m.Runs v) (time : t+1 ≤ span) (built : m.transitionFormula t = some f) :
    f.eval (m.assignment v start span) = true := by
  unfold Model.transitionFormula at built
  cases es : m.stateRows.mapM (m.nextFormula t) with
  | none => simp [es] at built
  | some fs =>
    simp [es] at built
    subst f
    exact (conj_map_eval es).mpr (fun (id,r) mem f encoded => next_formula_eval run.trace time (reg_loc mem) encoded)

private theorem init_formula_eval {m : Model} {v : Values} {span id r f}
    (run : m.Runs v) (reg : m.regAt id = some r)
    (built : m.initFormula 0 (id,r) = some f) :
    f.eval (m.assignment v 0 span) = true := by
  unfold Model.initFormula at built
  cases h : r.init with
  | none => simp [h] at built; simp [← built]
  | some i =>
    rw [h] at built
    exact (value_formula_eval run.trace (Nat.zero_le _) built).mpr (run.initialized _ _ _ reg h)

theorem init_eval {m : Model} {v : Values} {span f}
    (run : m.Runs v) (built : m.initialFormula = some f) :
    f.eval (m.assignment v 0 span) = true := by
  unfold Model.initialFormula at built
  cases es : m.stateRows.mapM (m.initFormula 0) with
  | none => simp [es] at built
  | some fs =>
    simp [es] at built
    subst f
    apply (conj_map_eval es).mpr
    intro (id,r) mem f eq
    exact init_formula_eval run (reg_loc mem) eq

theorem good_eval {m : Model} {v : Values} {start span t f}
    (run : m.WordTrace v) (time : t ≤ span) (built : m.goodFormula t = some f) :
    f.eval (m.assignment v start span) = true ↔ m.GoodAt v (start+t) := by
  unfold Model.goodFormula at built
  cases es : m.bads.toList.mapM (fun r => m.valueFormula t r 0) with
  | none => simp [es] at built
  | some fs =>
    simp [es] at built
    subst f
    rw [conj_map_eval es, Model.GoodAt]
    constructor
    · intro all r mem
      obtain ⟨g, eq⟩ := (mapM_success es).1 r mem
      exact (value_formula_eval run time eq).mp (all _ mem _ eq)
    · intro good r mem g eq
      exact (value_formula_eval run time eq).mpr (good _ mem)

private theorem bit_formula_eval {m : Model} {v : Values} {start span t b f}
    (time : t ≤ span) (built : m.bitFormula t b = some f) :
    f.eval (m.assignment v start span) = true ↔ b.holds (v (start+t)) := by
  unfold Model.bitFormula at built
  cases width : m.widthOf b.id with
  | none => simp [width] at built
  | some w =>
    by_cases bounded : b.bit < w
    · simp [width, bounded] at built
      subst f
      have valid : m.validRef ⟨b.id,w,false⟩ = true := by simp [Model.validRef, width]
      obtain ⟨n, loc, _⟩ := Model.validRef_iff.mp valid
      have inRange : b.id < m.entries.size := (Array.getElem?_eq_some_iff.mp loc).1
      have word := m.eval_word (v := v) (start := start) (width := w) time (by omega : b.id < m.entries.size+1)
      have bit : (BitVec.ofNat w (v (start+t) b.id)).getLsbD b.bit =
          (v (start+t) b.id).testBit b.bit := by
        rw [BitVec.getLsbD_ofNat]
        simp only [bounded, decide_true, Bool.true_and]
      cases polarity : b.inverted <;>
        simp only [polarity, ite_false, ite_true, Bool.false_eq_true, SourceBit.holds, word, eval_wordBit,
          BVLogicalExpr.eval_not, bit] <;> simp
    · simp [width, bounded] at built

private theorem cube_formula_eval {m : Model} {v : Values} {start span t c f}
    (time : t ≤ span) (built : m.cubeFormula t c = some f) :
    f.eval (m.assignment v start span) = true ↔ ¬ (∀ b ∈ c, b.holds (v (start+t))) := by
  unfold Model.cubeFormula at built
  cases es : c.mapM (m.bitFormula t) with
  | none => simp [es] at built
  | some fs =>
    simp [es] at built
    subst f
    rw [BVLogicalExpr.eval_not, not_true_iff, conj_map_eval es]
    constructor
    · intro neg all
      apply neg
      intro b mem f h
      exact (bit_formula_eval time h).mpr (all b mem)
    · intro neg all
      apply neg
      intro b mem
      obtain ⟨f, h⟩ := (mapM_success es).1 b mem
      exact (bit_formula_eval time h).mp (all b mem f h)

theorem invariant_eval {m : Model} {v : Values} {start span t c f}
    (time : t ≤ span) (built : m.invariantFormula t c = some f) :
    f.eval (m.assignment v start span) = true ↔ c.HoldsAt v (start+t) := by
  unfold Model.invariantFormula at built
  cases es : c.cubes.mapM (m.cubeFormula t) with
  | none => simp [es] at built
  | some fs =>
    simp [es] at built
    subst f
    rw [conj_map_eval es, Candidate.HoldsAt]
    constructor
    · intro all cube mem
      obtain ⟨f, h⟩ := (mapM_success es).1 cube mem
      exact (cube_formula_eval time h).mp (all cube mem f h)
    · intro inv cube mem f h
      exact (cube_formula_eval time h).mpr (inv cube mem)

private theorem premises_eval {m : Model} {c : Candidate} {v : Values} {start k : Nat}
    (run : m.WordTrace v) {fs : List Formula}
    (formula : (List.range k).mapM (fun t => do
      let good ← m.goodFormula t
      let inv ← m.invariantFormula t c
      return both good inv) = some fs)
    (prior : ∀ t < k, m.GoodAt v (start+t) ∧ c.HoldsAt v (start+t)) :
    (conj fs).eval (m.assignment v start k) = true := by
  apply (conj_map_eval formula).mpr
  intro t mem f enc
  have small := List.mem_range.mp mem
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at enc
  obtain ⟨g, gEq, i, iEq, rfl⟩ := enc
  rw [eval_both, Bool.and_eq_true]
  exact ⟨(good_eval run (by omega) gEq).mpr (prior t small).1,
    (invariant_eval (by omega) iEq).mpr (prior t small).2⟩

def Job.Violation (m : Model) (c : Candidate) (v : Values) (start : Nat) : Job → Prop
  | .base n => start = 0 ∧ ¬ (m.GoodAt v n ∧ c.HoldsAt v n)
  | .safety => (∀ t < c.depth, m.GoodAt v (start+t) ∧ c.HoldsAt v (start+t)) ∧
    ¬ m.GoodAt v (start+c.depth)
  | .preserve => (∀ t < c.depth, m.GoodAt v (start+t) ∧ c.HoldsAt v (start+t)) ∧
    m.GoodAt v (start+c.depth) ∧ ¬ c.HoldsAt v (start+c.depth)

theorem challenge_eval {m : Model} {c : Candidate} {v : Values} {start : Nat}
    {j : Job} {f : Formula} (run : m.Runs v) (violate : j.Violation m c v start)
    (converted : m.query c j = some f) :
    f.eval (m.assignment v start (j.span c)) = true := by
  unfold Model.query at converted
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at converted
  obtain ⟨allowed, allowedE, good, goodE, cond, condE, rfl⟩ := converted
  rw [conj_eval]
  intro f mem
  rcases List.mem_cons.mp mem with rfl | inAllowed
  · cases j with
    | base n =>
      obtain ⟨rfl, bad⟩ := violate
      simp only [Job.span, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at condE
      obtain ⟨inv, invE, rfl⟩ := condE
      simp only [Job.span] at goodE ⊢
      rw [BVLogicalExpr.eval_not, not_true_iff, eval_both, Bool.and_eq_true,
        good_eval run.trace (Nat.le_refl _) goodE, invariant_eval (Nat.le_refl _) invE]
      simpa using bad
    | safety =>
      simp only [Job.span, show (Job.safety == Job.safety) = true by decide, ite_true,
        Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at condE
      obtain ⟨prior, ePrior, _, rfl, rfl⟩ := condE
      rw [eval_both, Bool.and_eq_true, BVLogicalExpr.eval_not, not_true_iff,
        good_eval run.trace (Nat.le_refl _) goodE]
      exact ⟨premises_eval run.trace ePrior violate.1, violate.2⟩
    | preserve =>
      simp only [Job.span, show (Job.preserve == Job.safety) = false by decide, Bool.false_eq_true,
        ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at condE
      obtain ⟨prior, ePrior, inv, invE, _, rfl, rfl⟩ := condE
      simp only [Job.span] at goodE ⊢
      rw [eval_both, Bool.and_eq_true, eval_both, Bool.and_eq_true, BVLogicalExpr.eval_not, not_true_iff,
        good_eval run.trace (Nat.le_refl _) goodE, invariant_eval (Nat.le_refl _) invE]
      exact ⟨premises_eval run.trace ePrior violate.1, violate.2⟩
  · obtain ⟨fs, inList, member⟩ := List.mem_flatten.mp inAllowed
    obtain ⟨t, time, encoded⟩ := (mapM_success allowedE).2 fs |>.mp inList
    have within : t ≤ j.span c := by have := List.mem_range.mp time; omega
    unfold Model.allowedFormulas at encoded
    exact (conj_eval _).mp ((conj_map_eval encoded).mpr fun r mem f eq =>
      (value_formula_eval run.trace within eq).mpr (run.allowed _ r mem)) f member

def SameState (m : Model) (v : Values) (a b : Nat) :=
  ∀ id ∈ m.stateIds, v a id = v b id

def Simple (m : Model) (v : Values) (start k : Nat) :=
  ∀ a b, a < b → b ≤ k → ¬ SameState m v (start+a) (start+b)

private theorem pairBounds {a b k : Nat} (mem : (a,b) ∈ framePairs k) : a < b ∧ b ≤ k := by
  simp [framePairs, List.mem_flatMap] at mem
  obtain ⟨_, before, _, smaller, rfl, rfl⟩ := mem
  omega

private theorem hasState {m : Model} {id r} (loc : m.regAt id = some r) : id ∈ m.stateIds := by
  have bound : id < m.entries.size := by
    apply Classical.byContradiction
    intro h
    have : m.entries[id]? = none := Array.getElem?_eq_none (by omega)
    simp [Model.regAt, this] at loc
  simp [Model.stateIds, bound, loc]

private theorem shiftRun {m : Model} {v : Values} (run : m.Runs v) {a b : Nat} (before : a < b)
    (equal : SameState m v a b) :
    m.Runs (fun t => v (if t < a then t else t + (b-a))) := by
  let idx (t : Nat) := if t < a then t else t + (b-a)
  change m.Runs (fun t => v (idx t))
  refine ⟨⟨fun t => run.trace.node (idx t), ?_⟩, ?_, fun t => run.allowed (idx t)⟩
  · intro t id r ref atReg next
    have step := run.trace.nextValue (idx t) id r ref atReg next
    change v (idx (t+1)) id = ref.read (v (idx t) ref.id)
    by_cases join : t+1 = a
    · have first : idx t = t := by simp [idx, show t < a by omega]
      have last : idx (t+1) = b := by dsimp [idx]; split <;> omega
      rw [last, ← equal id (hasState atReg), ← join]
      simpa only [first] using step
    · have succ : idx (t+1) = idx t + 1 := by dsimp [idx]; split <;> split <;> omega
      rw [succ]
      exact step
  · intro id r val atReg init
    by_cases zer : a = 0
    · subst a
      simpa [idx] using (equal id (hasState atReg)).symm.trans (run.initialized _ _ _ atReg init)
    · simpa [idx, show 0 < a by omega] using run.initialized _ _ _ atReg init

private theorem distinct_eval {m : Model} {v : Values} {start k a b : Nat} {f : Formula}
    (run : m.WordTrace v) (ab : a < b) (bk : b ≤ k)
    (diff : ¬ SameState m v (start+a) (start+b))
    (built : distinctPair m a b = some f) :
    f.eval (m.assignment v start k) = true := by
  unfold distinctPair at built
  cases es : m.stateIds.mapM (statePair m a b) with
  | none => simp [es] at built
  | some fs =>
    simp [es] at built
    subst f
    rw [BVLogicalExpr.eval_not, Bool.not_eq_true']
    apply Classical.byContradiction
    intro wrong
    have same : (conj fs).eval (m.assignment v start k) = true := by
      cases h : (conj fs).eval (m.assignment v start k) <;> simp_all
    apply diff
    intro id mem
    obtain ⟨form, eqn⟩ := (mapM_success es).1 id mem
    have good := (conj_map_eval es).mp same id mem form eqn
    unfold statePair at eqn
    cases width : m.widthOf id with
    | none => simp [width] at eqn
    | some w =>
      simp [width] at eqn
      subst form
      have valid : m.validRef ⟨id,w,false⟩ = true := by simp [Model.validRef, width]
      simpa only [eval_eqWord, beq_iff_eq, BitVec.toNat_eq,
        m.eval_word_nat run (show a ≤ k by omega) valid, m.eval_word_nat run bk valid] using good

def Job.NeedsSimple (j : Job) (m : Model) (c : Candidate) (v : Values) (start : Nat) : Prop :=
  if j.simplePath c then Simple m v start c.depth else True

def Job.Checked (j : Job) (m : Model) (c : Candidate) : Prop :=
  ∀ v, m.Runs v → ∀ start, j.NeedsSimple m c v start → ¬ j.Violation m c v start

private theorem query_eval {m : Model} {c : Candidate} {j : Job} {v : Values} {start f}
    (run : m.Runs v) (simple : j.NeedsSimple m c v start)
    (violation : j.Violation m c v start) (query : j.query m c = some f) :
    f.eval (m.assignment v start (j.span c)) = true := by
  unfold Job.query at query
  cases raw : m.query c j with
  | none => simp [raw] at query
  | some body =>
    have sat := challenge_eval run violation raw
    by_cases path : j.simplePath c = true
    · have span : j.span c = c.depth := by cases j <;> simp_all [Job.simplePath, Job.span]
      simp only [raw, path, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at query
      obtain ⟨_, rfl, ps, ds, rfl⟩ := query
      rw [eval_both, Bool.and_eq_true]
      refine ⟨sat, (conj_map_eval ds).mpr ?_⟩
      intro (a,b) mem pf enc
      obtain ⟨ab,bk⟩ := pairBounds mem
      have noRepeat : Simple m v start c.depth := by simpa [Job.NeedsSimple, path] using simple
      rw [span]
      exact distinct_eval run.trace ab bk (noRepeat a b ab bk) enc
    · simp [raw, path] at query
      simpa [← query] using sat

private theorem definingBits_eval {a : BVExpr.Assignment} {f : Formula} {slot width}
    {bits : Nat → Formula} (built : definingBits slot width f = some bits)
    (holds : f.eval a = true) (i : Nat) (hi : i < width) :
    (bits i).eval a = ((BVExpr.var slot : BVExpr width).eval a).getLsbD i := by
  induction f generalizing bits with
  | const | not => simp [definingBits] at built
  | literal pred =>
    cases pred with
    | getLsbD => simp [definingBits] at built
    | @bin w lhs op rhs =>
      cases op <;> cases lhs <;> simp only [definingBits] at built <;> try contradiction
      split at built <;> try contradiction
      rename_i valid
      simp only [Bool.and_eq_true, beq_iff_eq] at valid
      obtain ⟨rfl,rfl⟩ := valid
      cases built
      have eq := beq_iff_eq.mp holds
      change (rhs.eval a).getLsbD i = _
      rw [eq]
  | gate op lhs rhs =>
    cases op <;> try {simp only [definingBits] at built; contradiction}
    cases lhs with
    | const | gate | not | ite => simp [definingBits] at built
    | literal pred =>
      cases pred with
      | bin => simp [definingBits] at built
      | @getLsbD w expr idx =>
        cases expr <;> simp only [definingBits] at built <;> try contradiction
        split at built <;> try contradiction
        rename_i valid
        simp only [Bool.and_eq_true, beq_iff_eq] at valid
        obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := valid
        obtain rfl : i = 0 := by omega
        cases built
        exact (beq_iff_eq.mp holds).symm
  | ite test yes no _ hy hn =>
    simp only [definingBits, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at built
    obtain ⟨y, ey, n, en, rfl⟩ := built
    cases choose : BVLogicalExpr.eval a test with
    | false =>
      simpa [BVLogicalExpr.eval_ite, choose] using hn en (by simpa [BVLogicalExpr.eval_ite, choose] using holds)
    | true =>
      simpa [BVLogicalExpr.eval_ite, choose] using hy ey (by simpa [BVLogicalExpr.eval_ite, choose] using holds)

private theorem equationAt_eval {m : Model} {j : Job} {v : Values} {start span t id width f}
    (run : m.Runs v) (time : t ≤ span) (reset : j.initializes = true → start = 0)
    (built : m.equationAt j t id = some (width, f)) :
    f.eval (m.assignment v start span) = true := by
  cases loc : m.entries[id]? with
  | none => simp [Model.equationAt, loc] at built
  | some entry =>
    cases entry with
    | other | sort => simp [Model.equationAt, loc] at built
    | node n =>
      simp only [Model.equationAt, loc, Option.bind_eq_bind, Option.bind_some] at built
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at built
      obtain ⟨formula, enc, _, rfl⟩ := built
      cases reg : m.regAt id with
      | none => exact row_formula_eval run.trace time loc (by simpa [reg] using enc)
      | some r =>
        cases t with
        | zero =>
          by_cases initial : j.initializes = true
          · obtain rfl := reset initial
            exact init_formula_eval run reg (by simpa [reg, initial] using enc)
          · simp [reg, initial] at enc
        | succ t => exact next_formula_eval run.trace time reg (by simpa [reg] using enc)

private theorem Circuit.bits_eval {a : BVExpr.Assignment} (s : Circuit) (bit : Nat → Formula) (n : Nat)
    (ok : s.cache.Inv a s.aig) :
    let ⟨out, refs⟩ := s.bits bit n
    out.cache.Inv a out.aig ∧
      ∀ i (hi : i < n), ⟦out.aig, refs.get i hi, a.toAIGAssignment⟧ = (bit i).eval a := by
  induction n with
  | zero => exact ⟨ok, by omega⟩
  | succ n ih =>
    rw [Circuit.bits]
    generalize built : s.bits bit n = previous at ih ⊢
    obtain ⟨out, refs⟩ := previous
    refine ⟨BVLogicalExpr.bitblastWithCache.go_Inv_of_Inv _ _ _ _ ih.1, ?_⟩
    intro i hi
    by_cases earlier : i < n
    · rw [AIG.RefVec.get_push_ref_lt _ _ _ earlier, AIG.RefVec.get_cast]
      have pref := BVLogicalExpr.bitblastWithCache_isPrefix_aig
        (expr := bit n) (aig := out.aig) (cache := out.cache)
      exact (AIG.denote.eq_of_isPrefix
        ⟨out.aig, refs.get i earlier⟩ _ pref).trans (ih.2 i earlier)
    · obtain rfl : i = n := by omega
      rw [AIG.RefVec.get_push_ref_eq]
      exact BVLogicalExpr.bitblastWithCache.go_eval_eq_eval _ _ _ _ ih.1

private def Circuit.ValidAt (s : Circuit) (a : BVExpr.Assignment) : Prop :=
  s.cache.Inv a s.aig

private theorem circuit_inv {m : Model} {c : Candidate} {j : Job} {v : Values} {start}
    (run : m.Runs v) (reset : j.initializes = true → start = 0) :
    let s := j.circuit m c
    s.cache.Inv (m.assignment v start (j.span c)) s.aig := by
  unfold Job.circuit
  refine List.foldlRecOn (motive := fun (s : Circuit) =>
    s.ValidAt (m.assignment v start (j.span c))) _ _
    (BVExpr.Cache.Inv_empty _) ?_
  intro s inv slot mem
  unfold Job.bindSlot
  split <;> try exact inv
  dsimp only
  split <;> try exact inv
  rename_i width formula equation
  split <;> try exact inv
  rename_i bits encoded
  unfold Circuit.bind
  generalize outEq : s.bits bits width = result
  obtain ⟨out, refs⟩ := result
  have all := s.bits_eval bits width inv
  rw [outEq] at all
  obtain ⟨nextInv, values⟩ := all
  refine BVExpr.Cache.Inv_insert _ _ _ nextInv ?_
  intro i hi
  have size : slot < m.windowSize (j.span c) := List.mem_range.mp mem
  have time : slot / (m.entries.size+1) ≤ j.span c := by
    have lt : slot / (m.entries.size+1) < j.span c + 1 :=
      Nat.div_lt_of_lt_mul (by simpa [Model.windowSize, Nat.mul_comm] using size)
    omega
  exact (values i hi).trans (definingBits_eval encoded (equationAt_eval run time reset equation) i hi)

theorem Job.replay_sound {m : Model} {c : Candidate} {j : Job} {lrat : String}
    (ok : j.replay m c lrat = true) : j.Checked m c := by
  intro v run start simple violation
  unfold Job.replay Job.cnf at ok
  cases query : j.query m c with
  | none => simp [query] at ok
  | some f =>
    let s := j.circuit m c
    let entry := (f.bitblastWithCache s.aig s.cache).result.val
    have check : Reflect.verifyCert (AIG.toCNF entry.relabelNat) lrat = true := by
      simpa only [query, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.any_some] using ok
    have unsat : entry.Unsat := by
      rw [← AIG.Entrypoint.relabelNat_unsat_iff, ← AIG.toCNF_equisat]
      exact Reflect.verifyCert_correct _ _ check
    have reset : j.initializes = true → start = 0 := by
      cases j <;> simp_all [Job.initializes, Job.Violation]
    let a := m.assignment v start (j.span c)
    have sound := BVLogicalExpr.bitblastWithCache.go_eval_eq_eval f s.aig a s.cache
      (circuit_inv run reset)
    have sat : ⟦entry, a.toAIGAssignment⟧ = true := sound.trans (query_eval run simple violation query)
    have impossible : ⟦entry, a.toAIGAssignment⟧ = false := unsat a.toAIGAssignment
    simp [sat] at impossible

theorem safeOfJobs {m : Model} {c : Candidate}
    (jobs : ∀ j ∈ c.jobs, j.Checked m c) : m.Safe := by
  classical
  have all (n : Nat) : ∀ v, m.Runs v → m.GoodAt v n ∧ c.HoldsAt v n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v run
      by_cases small : n < c.depth
      · apply Classical.byContradiction
        intro h
        exact jobs (.base n) (by simp [Candidate.jobs,small]) v run 0 (by trivial) ⟨rfl,h⟩
      · let s := n - c.depth
        have endAt : s+c.depth = n := by dsimp [s]; omega
        by_cases simple : if c.simple_path.getD false then Simple m v s c.depth else True
        · have prev : ∀ t < c.depth, m.GoodAt v (s+t) ∧ c.HoldsAt v (s+t) :=
            fun t ht => ih _ (by omega) v run
          have good : m.GoodAt v (s+c.depth) := by
            apply Classical.byContradiction
            intro h
            exact jobs .safety (by simp [Candidate.jobs]) v run s simple ⟨prev,h⟩
          have inv : c.HoldsAt v (s+c.depth) := by
            apply Classical.byContradiction
            intro h
            exact jobs .preserve (by simp [Candidate.jobs]) v run s simple ⟨prev,good,h⟩
          exact endAt ▸ ⟨good,inv⟩
        · have repeated : ∃ a b, a < b ∧ b ≤ c.depth ∧ SameState m v (s+a) (s+b) := by
            apply Classical.byContradiction
            intro never
            apply simple
            split
            · exact fun a b ab bk eq => never ⟨a,b,ab,bk,eq⟩
            · trivial
          obtain ⟨a,b,ab,bk,equal⟩ := repeated
          let d := b-a
          have short : n-d < n := by dsimp [d]; omega
          have later := shiftRun run (show s+a < s+b by omega) equal
          obtain ⟨g,i⟩ := ih (n-d) short _ later
          have last : (if n-d < s+a then n-d else n-d + (s+b-(s+a))) = n := by
            dsimp [d]; split <;> omega
          constructor
          · intro ref mem; simpa only [last] using g ref mem
          · intro cube mem; simpa only [last] using i cube mem
  exact fun v run t => (all t v run).1
end Hybrid.Btor
