import BtorGates
import Std.Sat.CNF.Dimacs

namespace Hybrid.Btor

open Lean Std.Sat Std.Tactic.BVDecide

structure SourceBit where
  id : Nat
  bit : Nat
  inverted : Bool
  deriving FromJson, DecidableEq

structure Candidate where
  depth : Nat
  cubes : List (List SourceBit)
  simple_path : Option Bool := none
  deriving FromJson

def Model.rows (m : Model) : List (Nat × Node) :=
  m.entries.toList.zipIdx.filterMap fun
    | (.node n, i) => some (i, n)
    | _ => none

def Model.stateRows (m : Model) : List (Nat × Register) :=
  m.rows.filterMap fun (id, _) => (m.regAt id).map (id, ·)

def Model.slot (m : Model) (t id : Nat) : Nat :=
  t * (m.entries.size + 1) + id

def Model.word (m : Model) (t id w : Nat) : BVExpr w :=
  .var (m.slot t id)

def Model.readWord (m : Model) (t : Nat) (r : Ref) : BVExpr r.width :=
  if r.inverted then .un .not (m.word t r.id r.width) else m.word t r.id r.width

def conj (xs : List Formula) : Formula :=
  match xs with
  | [] => .const true
  | [x] => x
  | x :: y :: zs =>
    let xs := x :: y :: zs
    let n := xs.length / 2
    both (conj (xs.take n)) (conj (xs.drop n))
termination_by xs.length
decreasing_by all_goals simp_all [List.length_take, List.length_drop] <;> omega

def Model.rowFormula (m : Model) (t : Nat) (entry : Nat × Node) : Option Formula :=
  let (id, n) := entry
  if n.expr.references.all m.validRef then
    n.formula (m.word t id n.width) (m.readWord t)
  else none

def Model.valueFormula (m : Model) (t : Nat) (r : Ref) (value : Nat) : Option Formula :=
  if m.validRef r && value < 2^r.width then
    some (eqWord (m.readWord t r) (wordConst r.width value))
  else none

def Model.initFormula (m : Model) (t : Nat) (entry : Nat × Register) : Option Formula :=
  match entry.2.init with
  | none => some (.const true)
  | some value => m.valueFormula t ⟨entry.1, entry.2.width, false⟩ value

def Model.nextFormula (m : Model) (t : Nat) (entry : Nat × Register) : Option Formula :=
  match entry.2.next with
  | none => some (.const true)
  | some r =>
    if h : r.width = entry.2.width then
      if m.validRef r && m.validRef ⟨entry.1, entry.2.width, false⟩ then
        some (eqWord (m.word (t+1) entry.1 entry.2.width) (retag h (m.readWord t r)))
      else none
    else none

def Model.bitFormula (m : Model) (t : Nat) (b : SourceBit) : Option Formula := do
  let w ← m.widthOf b.id
  if b.bit < w then
    let bit := wordBit (m.word t b.id w) b.bit
    some (if b.inverted then .not bit else bit)
  else none

def Model.cubeFormula (m : Model) (t : Nat) (c : List SourceBit) : Option Formula :=
  (fun xs => .not (conj xs)) <$> c.mapM (m.bitFormula t)

def Model.allowedFormulas (m : Model) (t : Nat) : Option (List Formula) :=
  m.constraints.toList.mapM (fun r => m.valueFormula t r 1)

def Model.logic (m : Model) (t : Nat) : Option Formula := do
  let rows ← m.rows.mapM (m.rowFormula t)
  let allowed ← m.allowedFormulas t
  return conj (rows ++ allowed)

def Model.initialFormula (m : Model) : Option Formula :=
  conj <$> m.stateRows.mapM (m.initFormula 0)

def Model.transitionFormula (m : Model) (t : Nat) : Option Formula :=
  conj <$> m.stateRows.mapM (m.nextFormula t)

def Model.goodFormula (m : Model) (t : Nat) : Option Formula :=
  conj <$> m.bads.toList.mapM (fun r => m.valueFormula t r 0)

def Model.invariantFormula (m : Model) (t : Nat) (c : Candidate) : Option Formula :=
  conj <$> c.cubes.mapM (m.cubeFormula t)

inductive Job where
  | base (n : Nat)
  | safety
  | preserve
  deriving DecidableEq

def Job.label : Job → String
  | .base n => s!"base-{n}"
  | .safety => "safety"
  | .preserve => "preserve"

def Candidate.jobs (c : Candidate) : List Job :=
  (List.range c.depth).map Job.base ++ [.safety, .preserve]

def Job.span (j : Job) (c : Candidate) : Nat :=
  match j with
  | .base n => n
  | _ => c.depth

def Job.initializes : Job → Bool
  | .base _ => true
  | _ => false

def Model.query (m : Model) (c : Candidate) (j : Job) : Option Formula := do
  let k := j.span c
  let allowed ← (List.range (k+1)).mapM m.allowedFormulas
  let good ← m.goodFormula k
  let condition ← (match j with
    | .base _ => do
      let inv ← m.invariantFormula k c
      return .not (both good inv)
    | .safety | .preserve => do
      let prior ← (List.range k).mapM fun t => do
        let good ← m.goodFormula t
        let inv ← m.invariantFormula t c
        return both good inv
      let goal ← if j == .safety then pure (.not good) else do
        let inv ← m.invariantFormula k c
        pure (both good (.not inv))
      return both (conj prior) goal : Option Formula)
  return conj (condition :: allowed.flatten)

def dimacsFor (f : Formula) : String := CNF.dimacs (AIG.toCNF f.bitblast.relabelNat)

def Model.stateIds (m : Model) : List Nat :=
  (List.range m.entries.size).filter fun id => (m.regAt id).isSome

def statePair (m : Model) (a b id : Nat) : Option Formula := do
  let w ← m.widthOf id
  return eqWord (m.word a id w) (m.word b id w)

def distinctPair (m : Model) (a b : Nat) : Option Formula := do
  let same ← m.stateIds.mapM (statePair m a b)
  return .not (conj same)

def framePairs (k : Nat) := (List.range (k+1)).flatMap fun b => (List.range b).map fun a => (a,b)

def Job.simplePath (j : Job) (c : Candidate) : Bool :=
  match j with
  | .base _ => false
  | _ => c.simple_path.getD false

def Job.query (j : Job) (m : Model) (c : Candidate) : Option Formula := do
  let f ← m.query c j
  if j.simplePath c then
    let ds ← (framePairs c.depth).mapM (fun (a,b) => distinctPair m a b)
    return both f (conj ds)
  else return f

/-- Read a gate or update equation as its output bits. The same gate equations
    also serve the standalone word-formula proofs. -/
def definingBits (slot width : Nat) : Formula → Option (Nat → Formula)
  | .literal (.bin (w := w) (.var out) .eq rhs) =>
      if out == slot && w == width then some (fun bit => wordBit rhs bit) else none
  | .gate .beq (.literal (.getLsbD (w := w) (.var out) idx)) rhs =>
      if out == slot && w == 1 && width == 1 && idx == 0 then some (fun _ => rhs) else none
  | .ite test yes no => do
      let y ← definingBits slot width yes
      let n ← definingBits slot width no
      return fun bit => .ite test (y bit) (n bit)
  | _ => none

def Model.equationAt (m : Model) (j : Job) (t id : Nat) : Option (Nat × Formula) := do
  let .node n ← m.entries[id]? | none
  let equation := match m.regAt id with
    | none => m.rowFormula t (id, n)
    | some r =>
      match t with
      | 0 => if j.initializes then m.initFormula 0 (id, r) else none
      | t+1 => m.nextFormula t (id, r)
  equation.map (n.width, ·)

private def Model.predecessors (m : Model) (t id : Nat) : List Nat :=
  match m.regAt id, t with
  | some r, t+1 => r.next.toList.map (fun ref => m.slot t ref.id)
  | _, _ =>
    match m.entries[id]? with
    | some (.node n) => n.expr.references.map (fun ref => m.slot t ref.id)
    | _ => []

def Model.windowSize (m : Model) (span : Nat) : Nat :=
  (span+1) * (m.entries.size+1)

/-- The parser orders combinational dependencies before their uses. Register
    dependencies are in the previous frame, so one reverse pass marks the cone. -/
private def Job.cone (j : Job) (m : Model) (c : Candidate) : Array Bool := Id.run do
  let k := j.span c
  let mut used := Array.replicate (m.windowSize k) false
  let states := if j.simplePath c then m.stateIds else []
  for t in [:k+1] do
    for r in m.constraints do
      used := used.set! (m.slot t r.id) true
    if !j.initializes || t == k then
      for r in m.bads do
        used := used.set! (m.slot t r.id) true
    if (j.initializes && t == k) || (!j.initializes && (t < k || j == .preserve)) then
      for cube in c.cubes do
        for bit in cube do
          used := used.set! (m.slot t bit.id) true
    for id in states do
      used := used.set! (m.slot t id) true
  let stride := m.entries.size+1
  for i in [:used.size] do
    let slot := used.size - i - 1
    if used[slot]! then
      for dep in m.predecessors (slot / stride) (slot % stride) do
        used := used.set! dep true
  return used

structure Circuit where
  aig : AIG BVBit
  cache : BVExpr.Cache aig

def Circuit.bits (s : Circuit) (bit : Nat → Formula) :
    (n : Nat) → (out : Circuit) × AIG.RefVec out.aig n
  | 0 => ⟨s, .empty⟩
  | n+1 =>
    let ⟨next, refs⟩ := s.bits bit n
    let b := (bit n).bitblastWithCache next.aig next.cache
    ⟨⟨b.result.val.aig, b.cache⟩, (refs.cast b.result.property).push b.result.val.ref⟩

def Circuit.bind (s : Circuit) (slot width : Nat) (bit : Nat → Formula) : Circuit :=
  let ⟨out, refs⟩ := s.bits bit width
  ⟨out.aig, out.cache.insert (.var slot) refs⟩

def Job.bindSlot (j : Job) (m : Model) (used : Array Bool) (s : Circuit) (slot : Nat) :
    Circuit :=
  if used[slot]! then
    let stride := m.entries.size+1
    match m.equationAt j (slot / stride) (slot % stride) with
    | some (width, f) =>
      match definingBits slot width f with
      | some bits => s.bind slot width bits
      | none => s
    | none => s
  else s

def Job.circuit (j : Job) (m : Model) (c : Candidate) : Circuit :=
  (List.range (m.windowSize (j.span c))).foldl (j.bindSlot m (j.cone m c)) ⟨.empty, .empty⟩

def Job.cnf (j : Job) (m : Model) (c : Candidate) : Option (CNF Nat) := do
  let f ← j.query m c
  let s := j.circuit m c
  return AIG.toCNF (f.bitblastWithCache s.aig s.cache).result.val.relabelNat

def Job.replay (m : Model) (c : Candidate) (j : Job) (lrat : String) : Bool :=
  (j.cnf m c).any (fun cnf => Reflect.verifyCert cnf lrat)

end Hybrid.Btor
