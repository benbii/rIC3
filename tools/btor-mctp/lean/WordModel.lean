import Btor

namespace Hybrid.Btor

private def Expr.isInput : Expr → Bool
  | .input => true
  | _ => false

private def sameRow (native cut : Model) (id : Nat) : Bool :=
  match cut.entries[id]? with
  | some (.node c) =>
    match native.entries[id]? with
    | some (.node n) => c.width == n.width && (c.expr.isInput || decide (c.expr = n.expr))
    | _ => false
  | _ => true

/-- Check the node equations, register updates and constraints of a word cut. -/
def wordCut (native cut : Model) : Bool :=
  decide (native.registers = cut.registers) &&
    decide (native.constraints = cut.constraints) &&
    (List.range cut.entries.size).all (sameRow native cut)

private theorem rowMatch {native cut : Model} {i : Nat} {c : Node}
    (check : (List.range cut.entries.size).all (sameRow native cut) = true)
    (e : cut.entries[i]? = some (.node c)) :
    ∃ n, native.entries[i]? = some (.node n) ∧ c.width = n.width ∧
      (c.expr.isInput = true ∨ c.expr = n.expr) := by
  have idx := (Array.getElem?_eq_some_iff.mp e).1
  have ok := List.all_eq_true.mp check i (List.mem_range.mpr idx)
  simp only [sameRow, e] at ok
  cases orig : native.entries[i]? with
  | none => simp [orig] at ok
  | some entry =>
    cases entry with
    | other | sort => simp [orig] at ok
    | node n =>
      simp only [orig, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      exact ⟨n, rfl, ok.1, ok.2⟩

private theorem sameRegister {native cut : Model} {id : Nat} {r : Register}
    (rows : (List.range cut.entries.size).all (sameRow native cut) = true)
    (regs : native.registers = cut.registers)
    (loc : cut.regAt id = some r) :
    native.regAt id = some r := by
  unfold Model.regAt at loc
  cases atCut : cut.entries[id]? with
  | none => simp [atCut] at loc
  | some entry =>
    cases entry with
    | other | sort => simp [atCut] at loc
    | node c =>
      obtain ⟨nativeRow, atNative, _, same⟩ := rowMatch rows atCut
      cases state : c.expr with
      | state slot =>
        have shared : nativeRow.expr = .state slot := by
          rcases same with input | same
          · simp [Expr.isInput, state] at input
          · exact same.symm.trans state
        have slotOK : cut.registers[slot]? = some r := by simpa [atCut, state] using loc
        simpa [Model.regAt, atNative, shared, regs] using slotOK
      | _ => simp_all

theorem wordCut_regAt {native cut : Model} {id : Nat} {r : Register}
    (ok : wordCut native cut = true) (location : cut.regAt id = some r) :
    native.regAt id = some r := by
  simp only [wordCut, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact sameRegister ok.2 ok.1.1 location

theorem wordCut_sound {native cut : Model} (ok : wordCut native cut = true)
    {v : Values} (trace : native.WordTrace v) : cut.WordTrace v := by
  simp only [wordCut, Bool.and_eq_true, decide_eq_true_eq] at ok
  have regs := ok.1.1
  have rows := ok.2
  constructor
  · intro t id c cutRow
    obtain ⟨n, sourceRow, width, expr⟩ := rowMatch rows cutRow
    obtain ⟨bound, equality⟩ := trace.node t id n sourceRow
    constructor
    · simpa only [width] using bound
    · rcases expr with input | same
      · cases h : c.expr <;> simp_all [Expr.isInput, Node.equation]
      · simpa only [Node.equation, same, width] using equality
  · intro t id r n loc next
    exact trace.nextValue t id r n (sameRegister rows regs loc) next

private def ExtOpcode : Expr → Bool
  | .literal x => x < 2
  | .slice _ _ => true
  | .binary "and" a b | .binary "or" a b => a.width == 1 && b.width == 1
  | _ => false

private def inBounds (m : Model) (r : Ref) : Bool := r.id < m.entries.size

def Model.closed (m : Model) : Bool :=
  m.entries.all (fun e => match e with
    | .node n => n.expr.references.all (inBounds m)
    | _ => true) &&
  m.registers.all (fun reg => reg.next.all (inBounds m)) &&
  m.constraints.all (inBounds m) &&
  m.bads.all (inBounds m)

theorem constraintsInBounds {m : Model} (closed : m.closed = true)
    {r : Ref} (mem : r ∈ m.constraints.toList) : r.id < m.entries.size := by
  simp only [Model.closed, Bool.and_eq_true] at closed
  exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp closed.1.2 r (Array.mem_toList_iff.mp mem))

theorem badsInBounds {m : Model} (closed : m.closed = true)
    {r : Ref} (mem : r ∈ m.bads.toList) : r.id < m.entries.size := by
  simp only [Model.closed, Bool.and_eq_true] at closed
  exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp closed.2 r (Array.mem_toList_iff.mp mem))

private theorem nodesInBounds {m : Model} (closed : m.closed = true)
    {id : Nat} {n : Node} (point : m.entries[id]? = some (.node n))
    {r : Ref} (mem : r ∈ n.expr.references) : r.id < m.entries.size := by
  simp only [Model.closed, Bool.and_eq_true] at closed
  exact of_decide_eq_true (List.all_eq_true.mp
    (Array.all_eq_true_iff_forall_mem.mp closed.1.1.1 (.node n) (Array.mem_iff_getElem?.mpr ⟨id, point⟩)) r mem)

private theorem nextInBounds {m : Model} (closed : m.closed = true)
    {id : Nat} {q : Register} {r : Ref} (point : m.regAt id = some q) (next : q.next = some r) :
    r.id < m.entries.size := by
  simp only [Model.closed, Bool.and_eq_true] at closed
  have mem : q ∈ m.registers := by
    unfold Model.regAt at point
    cases recAt : m.entries[id]? with
    | none => simp [recAt] at point
    | some entry =>
      cases entry with
      | other | sort => simp_all
      | node n =>
        cases rule : n.expr with
        | state slot => exact Array.mem_iff_getElem?.mpr ⟨slot, by simpa [recAt, rule] using point⟩
        | _ => simp_all
  have h := Array.all_eq_true_iff_forall_mem.mp closed.1.1.2 q mem
  exact of_decide_eq_true (by simpa only [next, Option.all_some, inBounds] using h)

private def addedBit (m : Model) (id : Nat) : Bool :=
  match m.entries[id]? with
  | some (.node n) => n.width == 1 && ExtOpcode n.expr &&
      n.expr.references.all fun r => r.id < id && m.validRef r
  | _ => false

/-- Witness nodes compute predicates but introduce no free inputs, registers,
    assumptions or assertion changes. -/
def checkedExtension (m w : Model) : Bool :=
  m.entries.size ≤ w.entries.size && m.closed &&
  decide (m.registers = w.registers) &&
  decide (m.constraints = w.constraints) &&
  decide (m.observations = w.observations) &&
  (List.range w.entries.size).all fun id =>
    if id < m.entries.size then decide (w.entries[id]? = m.entries[id]?)
    else addedBit w id

private def completion (m : Model) (oldCount : Nat) (v : Values) (t id : Nat) : Nat :=
  if id < oldCount then v t id
  else
    match m.entries[id]? with
    | some (.node n) =>
      n.expr.eval n.width (fun r => if r.id < id then r.read (completion m oldCount v t r.id) else 0)
    | _ => 0
termination_by id

private theorem Ref.read_lt (r : Ref) {x : Nat} (lt : x < 2^r.width) :
    r.read x < 2^r.width := by
  unfold Ref.read
  split
  · have : 0 < 2^r.width := Nat.two_pow_pos _
    omega
  · exact lt

private theorem eval_congr_on_refs (e : Expr) (w : Nat) {f g : Ref → Nat}
    (eq : ∀ r ∈ e.references, f r = g r) :
    e.eval w f = e.eval w g := by
  cases e <;> simp_all [Expr.references, Expr.eval]

private theorem eval_bit_lt (e : Expr) (shape : ExtOpcode e = true) (f : Ref → Nat)
    (bits : ∀ r ∈ e.references, r.width = 1 → f r < 2) :
    e.eval 1 f < 2 := by
  cases e with
  | literal x => simpa [ExtOpcode, Expr.eval] using shape
  | slice a lo => exact Nat.mod_lt _ (by decide)
  | binary op a b =>
    by_cases hand : op = "and"
    · subst op
      simp [ExtOpcode, Expr.references] at shape bits
      exact Nat.and_lt_two_pow (n := 1) _ (bits.2 shape.2)
    · by_cases hor : op = "or"
      · subst op
        simp [ExtOpcode, Expr.references] at shape bits
        exact Nat.or_lt_two_pow (n := 1) (bits.1 shape.1) (bits.2 shape.2)
      · simp [ExtOpcode, hand, hor] at shape
  | _ => simp_all [ExtOpcode]

structure Model.Runs (m : Model) (v : Values) : Prop where
  trace : m.WordTrace v
  initialized : ∀ id r i, m.regAt id = some r → r.init = some i → v 0 id = i
  allowed : ∀ t r, r ∈ m.constraints.toList → r.read (v t r.id) = 1

def Model.GoodAt (m : Model) (v : Values) (t : Nat) : Prop :=
  ∀ r ∈ m.bads.toList, r.read (v t r.id) = 0

def Model.Safe (m : Model) : Prop :=
  ∀ v, m.Runs v → ∀ t, m.GoodAt v t

theorem wordCut_runs {m cut : Model} (ok : wordCut m cut = true)
    {v : Values} (trace : m.Runs v) : cut.Runs v := by
  refine ⟨wordCut_sound ok trace.trace, ?_, ?_⟩
  · intro id r i atCut iv
    have atNative := wordCut_regAt ok atCut
    exact trace.initialized _ _ _ atNative iv
  · intro t r mem
    simp only [wordCut, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [← ok.1.2] at mem
    exact trace.allowed _ _ mem

theorem extension_sound {m w : Model} (ok : checkedExtension m w = true) {v : Values}
    (run : m.Runs v) :
    ∃ u, w.Runs u ∧ ∀ t id, id < m.entries.size → u t id = v t id := by
  simp only [checkedExtension, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨size, closed⟩, regs⟩, constr⟩, _⟩, entries⟩ := ok
  let u := completion w m.entries.size v
  have keep : ∀ t id, id < m.entries.size → u t id = v t id := by
    intro t id small
    change completion w m.entries.size v t id = _
    rw [completion, ite_eq_left small]
  have sameEntries : ∀ id, id < m.entries.size → w.entries[id]? = m.entries[id]? := by
    intro id small
    have cap : id < w.entries.size := Nat.lt_of_lt_of_le small size
    have h := List.all_eq_true.mp entries id (List.mem_range.mpr cap)
    simpa [small] using h
  have extra : ∀ id, m.entries.size ≤ id → id < w.entries.size → addedBit w id = true := by
    intro id low hi
    simpa [Nat.not_lt.mpr low] using List.all_eq_true.mp entries id (List.mem_range.mpr hi)
  have range : ∀ t id n, w.entries[id]? = some (.node n) → u t id < 2^n.width := by
    intro t id
    induction id using Nat.strongRecOn with
    | ind id ih =>
      intro n atW
      by_cases small : id < m.entries.size
      · rw [keep t id small]
        exact (run.trace.node _ _ _ ((sameEntries _ small).symm.trans atW)).1
      · have h := extra id (Nat.le_of_not_gt small) (Array.getElem?_eq_some_iff.mp atW).1
        simp only [addedBit, atW, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨width, shape⟩, references⟩ := h
        change completion w m.entries.size v t id < _
        rw [completion, ite_eq_right small, atW]
        dsimp only
        rw [width]
        apply eval_bit_lt _ shape
        intro r mem bit
        have h := List.all_eq_true.mp references r mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [ite_eq_left h.1]
        unfold Model.validRef Model.widthOf at h
        cases atRef : w.entries[r.id]? with
        | none => simp [atRef] at h
        | some e =>
          cases e with
          | other | sort => simp [atRef] at h
          | node q =>
            have width : q.width = r.width := by simpa [atRef] using h.2
            have good := r.read_lt (width ▸ ih r.id h.1 q atRef)
            simpa only [bit, Nat.reducePow] using good
  have agrees : ∀ id r, w.regAt id = some r → m.regAt id = some r ∧ id < m.entries.size := by
    intro id r reg
    unfold Model.regAt at reg
    cases atW : w.entries[id]? with
    | none => simp [atW] at reg
    | some entry =>
      cases entry with
      | other | sort => simp [atW] at reg
      | node n =>
        cases state : n.expr with
        | state slot =>
          have small : id < m.entries.size := by
            by_cases small : id < m.entries.size
            · exact small
            · have impossible := extra id (Nat.le_of_not_gt small) (Array.getElem?_eq_some_iff.mp atW).1
              simp [addedBit, atW, state, ExtOpcode] at impossible
          have atM := (sameEntries _ small).symm.trans atW
          exact ⟨by simpa [Model.regAt, atW, atM, state, regs] using reg, small⟩
        | _ => simp_all
  refine ⟨u, ⟨⟨?_, ?_⟩, ?_, ?_⟩, keep⟩
  · intro t id n atW
    constructor
    · exact range t id n atW
    · by_cases small : id < m.entries.size
      · have atM := (sameEntries _ small).symm.trans atW
        have eq := (run.trace.node t id n atM).2
        cases e : n.expr with
        | input | state => simp [Node.equation, e]
        | _ =>
          simp only [Node.equation, e] at eq ⊢
          rw [keep t id small, eq]
          apply eval_congr_on_refs
          intro r mem
          -- Only source references of original nodes are used here.
          have old := nodesInBounds closed atM (r := r) (by simpa [e] using mem)
          rw [keep t r.id old]
      · have h := extra id (Nat.le_of_not_gt small) (Array.getElem?_eq_some_iff.mp atW).1
        simp only [addedBit, atW, Bool.and_eq_true] at h
        cases e : n.expr with
        | input | state => simp [Node.equation, e]
        | _ =>
          simp only [Node.equation, e]
          change completion w m.entries.size v t id = _
          rw [completion, ite_eq_right small, atW]
          dsimp only
          rw [e]
          apply eval_congr_on_refs
          intro r mem
          have loc := List.all_eq_true.mp h.2 r (by simpa [e] using mem)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at loc
          rw [ite_eq_left loc.1]
  · intro t id r n location next
    obtain ⟨atM, small⟩ := agrees id r location
    have sourceSmall := nextInBounds closed atM next
    rw [keep _ _ small, keep _ _ sourceSmall]
    exact run.trace.nextValue _ _ _ _ atM next
  · intro id r i location init
    obtain ⟨atM, small⟩ := agrees id r location
    rw [keep _ _ small]
    exact run.initialized _ _ _ atM init
  · intro t r mem
    rw [← constr] at mem
    rw [keep _ _ (constraintsInBounds closed mem)]
    exact run.allowed _ _ mem

theorem safeOfExtension {cut witness : Model} (ext : checkedExtension cut witness = true)
    (safe : witness.Safe) : cut.Safe := by
  have shape := ext
  simp only [checkedExtension, Bool.and_eq_true, decide_eq_true_eq] at shape
  obtain ⟨⟨⟨⟨⟨_, closed⟩, _⟩, _⟩, same⟩, _⟩ := shape
  intro v run t r mem
  obtain ⟨u, wrun, kept⟩ := extension_sound ext run
  rw [← kept t r.id (badsInBounds closed mem)]
  exact safe u wrun t r (by simpa [Model.bads, ← same] using mem)

end Hybrid.Btor
