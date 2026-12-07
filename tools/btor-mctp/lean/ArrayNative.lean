import WordReplaySound
import Lean.Util.CollectAxioms

namespace Hybrid.Btor

structure MemorySort where
  indexWidth : Nat
  dataWidth : Nat
  deriving Inhabited, DecidableEq

inductive MemoryOp where
  | state
  | store (array : Nat) (index value : Ref)
  | choose (cond : Ref) (yes no : Nat)
  deriving Inhabited, DecidableEq

structure MemoryNode where
  id : Nat
  sort : MemorySort
  op : MemoryOp
  deriving Inhabited, DecidableEq

structure MemoryRead where
  id : Nat
  array : Nat
  sort : MemorySort
  index : Ref
  deriving Inhabited, DecidableEq

structure MemoryModel where
  words : Model
  nodes : Array MemoryNode
  reads : Array MemoryRead
  next : Array (Nat × Nat)
  deriving Inhabited

private def lookupMemory (nodes : Array MemoryNode) (token : String)
    (sort : MemorySort) : Except String MemoryNode := do
  let id ← natural token
  let n ← need (nodes.find? (·.id == id)) s!"unknown memory node {token}"
  expect (n.sort == sort) s!"wrong array sort at {id}"
  return n

private def arrayRows := ["state", "write", "ite", "next"]

def splitMemory (text : String) : Except String (String × Array (List String)) := do
  let mut scalar := #[]
  let mut mem : Array (List String) := #[]
  let mut sorts : Array String := #[]
  let mut last := 0
  for line in text.splitOn "\n" do
    let f := fields line
    if let id :: op :: sort :: args := f then
      let value ← natural id
      expect (last < value) "node identifiers must be strictly increasing"
      last := value
      if op == "sort" && sort == "array" then
        sorts := sorts.push id
        mem := mem.push f
      else if op == "read" then
        expect (args.length == 2 || args.length == 3) "malformed read"
        scalar := scalar.push s!"{id} input {sort} cut_read_{id}"
        mem := mem.push f
      else if !["bad", "constraint", "output", "sort"].contains op && sorts.contains sort then
        expect (arrayRows.contains op) s!"unsupported array operation {op}"
        mem := mem.push f
      else scalar := scalar.push (String.intercalate " " f)
    else if !f.isEmpty then throw s!"malformed record {line}"
  return (String.intercalate "\n" scalar.toList ++ "\n", mem)

private def parseMemoryRows (scalar : String) (records : Array (List String)) : Except String MemoryModel := do
  let words ← parse scalar
  let mut sorts : Array (String × MemorySort) := #[]
  let mut nodes : Array MemoryNode := #[]
  let mut reads : Array MemoryRead := #[]
  let mut updates : Array (Nat × Nat) := #[]
  for entry in records do
    match entry with
    | [id, "sort", "array", idx, elem] =>
        expect ((← natural idx) < (← natural id) && (← natural elem) < (← natural id))
          "forward array sort operand"
        let width ← words.sortWidth idx
        let data ← words.sortWidth elem
        sorts := sorts.push (id, ⟨width, data⟩)
    | id :: "read" :: data :: src :: address :: tail =>
        let _ ← operands 0 tail
        let id ← natural id
        let srcId ← natural src
        let array ← need (nodes.find? (·.id == srcId)) s!"unknown memory {srcId}"
        let dataWidth ← words.sortWidth data
        expect (array.sort.dataWidth == dataWidth) "read data size mismatch"
        let r ← words.ref address
        expect (r.id < id && r.width == array.sort.indexWidth) "invalid read index"
        reads := reads.push ⟨id, srcId, array.sort, r⟩
    | id :: op :: sort :: args =>
        let id ← natural id
        let sort ← need ((sorts.find? (·.1 == sort)).map Prod.snd) "bad array sort"
        match op, args with
        | "state", _ =>
            let _ ← operands 0 args
            nodes := nodes.push ⟨id, sort, .state⟩
        | "write", src :: index :: data :: tail =>
            let _ ← operands 0 tail
            let source ← lookupMemory nodes src sort
            let r ← words.ref index
            let d ← words.ref data
            expect (r.id < id && d.id < id && r.width == sort.indexWidth && d.width == sort.dataWidth)
              "invalid store operands"
            nodes := nodes.push ⟨id, sort, .store source.id r d⟩
        | "ite", cond :: yes :: no :: tail =>
            let _ ← operands 0 tail
            let c ← words.ref cond
            let yes ← lookupMemory nodes yes sort
            let no ← lookupMemory nodes no sort
            expect (c.id < id && c.width == 1) "invalid array selector"
            nodes := nodes.push ⟨id, sort, .choose c yes.id no.id⟩
        | "next", state :: rhs :: tail =>
            let _ ← operands 0 tail
            let src ← lookupMemory nodes state sort
            let dst ← lookupMemory nodes rhs sort
            let .state := src.op | throw "array next target must be state"
            expect (!(updates.any (·.1 == src.id))) "duplicate array next"
            updates := updates.push (src.id, dst.id)
        | _, _ => throw s!"unknown array record {entry}"
    | _ => throw s!"unknown array record {entry}"
  expect (nodes.all fun n => match n.op with
    | .state => updates.any (·.1 == n.id)
    | _ => true) "array state missing its update"
  return ⟨words, nodes, reads, updates⟩

def parseMemoryModel (text : String) : Except String MemoryModel := do
  let (scalar, records) ← splitMemory text
  parseMemoryRows scalar records

abbrev MemoryValues := Nat → Nat → Nat → Nat

def Ref.atTime (r : Ref) (v : Values) (t : Nat) : Nat := r.read (v t r.id)

structure MemoryModel.Runs (m : MemoryModel) (v : Values) (mem : MemoryValues) : Prop where
  scalar : m.words.Runs v
  inRange : ∀ t n, n ∈ m.nodes.toList → ∀ index, mem t n.id index < 2 ^ n.sort.dataWidth
  read : ∀ t r, r ∈ m.reads.toList → v t r.id = mem t r.array (r.index.atTime v t)
  eval : ∀ t n, n ∈ m.nodes.toList → ∀ index,
    match n.op with
    | .state => True
    | .store src address data =>
        mem t n.id index =
          if index = address.atTime v t then data.atTime v t else mem t src index
    | .choose c yes no =>
        mem t n.id index = if c.atTime v t = 1 then mem t yes index else mem t no index
  update : ∀ t n, n ∈ m.next.toList → ∀ i, mem (t+1) n.1 i = mem t n.2 i

def MemoryModel.Safe (m : MemoryModel) : Prop :=
  ∀ v mem, m.Runs v mem → ∀ t, m.words.GoodAt v t

def assertionPairs (native cut : Model) : List (Observation × Observation) :=
  let original := native.observations.toList
  let reduced := cut.observations.toList
  if original = reduced then original.zip reduced
  else original.filterMap fun a =>
    (reduced.find? (·.label == a.label)).map (a, ·)

private def uniqueLabels (observations : List Observation) : Bool :=
  observations.all (·.label.isSome) && decide (observations.map Observation.label).Nodup

def pairedAssertions (native cut : Model) : Bool :=
  let original := native.observations.toList
  let reduced := cut.observations.toList
  let pairs := assertionPairs native cut
  !original.isEmpty &&
  (decide (original = reduced) || (uniqueLabels original && uniqueLabels reduced)) &&
  decide (pairs.map Prod.fst = original) &&
  decide ((pairs.map Prod.snd).Perm reduced) &&
  pairs.all fun (a, b) => a.label == b.label

def changedAssertions (native cut : Model) : List (Ref × Ref) :=
  ((assertionPairs native cut).map fun (a, b) => (a.ref, b.ref)).filter fun (a, b) => a != b

def AssertionAgreement (full : MemoryModel) (cut : Model) : Prop :=
  ∀ a b, (a, b) ∈ changedAssertions full.words cut →
    ∀ v mem, full.Runs v mem → (∀ t, cut.GoodAt v t) → ∀ t,
      b.read (v t b.id) = 0 → a.read (v t a.id) = 0

def addedConstraints (native cut : Model) : List Ref :=
  cut.constraints.toList.filter fun r => !native.constraints.contains r

def ConstraintAgreement (full : MemoryModel) (cut : Model) : Prop :=
  ∀ r ∈ addedConstraints full.words cut, ∀ v mem, full.Runs v mem → ∀ t, r.atTime v t = 1

theorem fullSafety {full : MemoryModel} {cut : Model}
    (paired : pairedAssertions full.words cut = true)
    (shape : wordCut full.words {cut with constraints := full.words.constraints} = true)
    (safe : cut.Safe) (agree : AssertionAgreement full cut)
    (constraints : ConstraintAgreement full cut) : full.Safe := by
  intro v mem run t r member
  have projected := wordCut_runs shape run.scalar
  have cutRun : cut.Runs v := by
    refine ⟨⟨projected.trace.node, projected.trace.nextValue⟩, projected.initialized, ?_⟩
    intro s ref used
    by_cases known : ref ∈ full.words.constraints.toList
    · exact run.scalar.allowed s ref known
    · apply constraints ref _ v mem run s
      exact List.mem_filter.mpr ⟨used, by simpa using known⟩
  have proof : ∀ t, cut.GoodAt v t := safe v cutRun
  simp only [pairedAssertions, Bool.and_eq_true, decide_eq_true_eq] at paired
  have left := paired.1.1.2
  have right := paired.1.2
  simp only [Model.bads, Array.toList_map, List.mem_map] at member
  obtain ⟨observation, original, rfl⟩ := member
  rw [← left, List.mem_map] at original
  obtain ⟨p, inPairs, rfl⟩ := original
  have reduced := right.mem_iff.mp (List.mem_map_of_mem inPairs)
  have passes := proof t p.2.ref (by
    simp only [Model.bads, Array.toList_map]
    exact List.mem_map_of_mem reduced)
  by_cases same : p.1.ref = p.2.ref
  · simpa only [same] using passes
  · apply agree p.1.ref p.2.ref _ v mem run proof t passes
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem inPairs, by simpa [bne_iff_ne] using same⟩

theorem memory_parsed (text : String) (ok : (parseMemoryModel text).toOption.isSome = true) :
    parseMemoryModel text = .ok ((parseMemoryModel text).toOption.getD default) := by
  generalize parseMemoryModel text = result at ok ⊢
  cases result <;> simp [Except.toOption] at *

open Lean Elab Command in
elab "#audit_axioms " decl:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let used ← collectAxioms name
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in used do
    let native := match ax with
      | .str (.str (.str _ "_native") tactic) label =>
        (tactic == "native_decide" || tactic == "bv_decide") && label.startsWith "ax_"
      | _ => false
    unless allowed.contains ax || native do throwError "{name} depends on the unapproved axiom {ax}"

end Hybrid.Btor
