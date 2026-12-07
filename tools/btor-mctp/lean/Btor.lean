import Lean

namespace Hybrid.Btor

structure Ref where
  id : Nat
  width : Nat
  inverted : Bool := false
  deriving Inhabited, DecidableEq, Lean.ToExpr

inductive Expr where
  | literal (value : Nat)
  | state (slot : Nat)
  | input
  | unary (op : String) (arg : Ref)
  | binary (op : String) (lhs rhs : Ref)
  | mux (cond yes no : Ref)
  | slice (arg : Ref) (low : Nat)
  | extend (arg : Ref) (signed : Bool)
  deriving Inhabited, DecidableEq, Lean.ToExpr

def mask (width value : Nat) := value % (2 ^ width)

def Ref.read (ref : Ref) (value : Nat) : Nat :=
  if ref.inverted then 2 ^ ref.width - 1 - value else value

def Expr.references : Expr → List Ref
  | .unary _ a | .slice a _ | .extend a _ => [a]
  | .binary _ a b => [a, b]
  | .mux c a b => [c, a, b]
  | _ => []

def Expr.eval (width : Nat) (read : Ref → Nat) : Expr → Nat
  | .literal value => value
  | .state _ | .input => 0 -- Supplied by the execution, outside the gate equations.
  | .slice a low => mask width (read a >>> low)
  | .mux c a b => if read c == 1 then read a else read b
  | .extend a signed =>
      if signed && read a >= 2 ^ (a.width - 1)
      then read a + (2 ^ width - 2 ^ a.width)
      else read a
  | .unary op a =>
      let x := read a
      match op with
      | "not" => 2 ^ width - 1 - x
      | "neg" => mask width (2 ^ width - x)
      | "redor" => if x == 0 then 0 else 1
      | "redand" => if x == 2 ^ a.width - 1 then 1 else 0
      | _ => 0 -- The parser admits only the operations above.
  | .binary op a b =>
      let x := read a
      let y := read b
      match op with
      | "and" => x &&& y
      | "or" => x ||| y
      | "xor" => x ^^^ y
      | "add" => mask width (x + y)
      | "sub" => mask width (2 ^ width + x - y)
      | "mul" => mask width (x * y)
      | "sll" => if y >= width then 0 else mask width (x <<< y)
      | "srl" => if y >= width then 0 else x >>> y
      | "sra" => ((BitVec.ofNat width x).sshiftRight y).toNat
      | "udiv" => if y == 0 then 2^width - 1 else x / y
      | "urem" => x % y
      | "sdiv" => ((BitVec.ofNat width x).smtSDiv (BitVec.ofNat width y)).toNat
      | "srem" => ((BitVec.ofNat width x).srem (BitVec.ofNat width y)).toNat
      | "concat" => (x <<< b.width) ||| y
      | "eq" => if x == y then 1 else 0
      | "neq" => if x != y then 1 else 0
      | "ult" => if x < y then 1 else 0
      | "ulte" => if x <= y then 1 else 0
      | "ugt" => if x > y then 1 else 0
      | "ugte" => if x >= y then 1 else 0
      | "slt" => if (BitVec.ofNat a.width x).toInt < (BitVec.ofNat b.width y).toInt then 1 else 0
      | "sgte" => if (BitVec.ofNat a.width x).toInt ≥ (BitVec.ofNat b.width y).toInt then 1 else 0
      | _ => 0 -- The parser admits only the operations above.

structure Node where
  width : Nat
  expr : Expr
  constant : Option Nat := none
  deriving Inhabited, DecidableEq, Lean.ToExpr

inductive Entry where
  | other
  | sort (width : Nat)
  | node (node : Node)
  deriving Inhabited, DecidableEq, Lean.ToExpr

structure Register where
  width : Nat
  init : Option Nat := none
  next : Option Ref := none
  deriving Inhabited, DecidableEq, Lean.ToExpr

structure Observation where
  label : Option String
  ref : Ref
  deriving Inhabited, DecidableEq, Lean.ToExpr

structure Model where
  entries : Array Entry := #[.other]
  registers : Array Register := #[]
  constraints : Array Ref := #[]
  observations : Array Observation := #[]
  deriving Inhabited

def Model.bads (m : Model) : Array Ref := m.observations.map Observation.ref

def Model.widthOf (m : Model) (id : Nat) : Option Nat :=
  match m.entries[id]? with
  | some (.node n) => some n.width
  | _ => none

def Model.validRef (m : Model) (r : Ref) : Bool := m.widthOf r.id == some r.width

def need (value : Option α) (message : String) : Except String α :=
  value.elim (.error message) .ok

def natural (token : String) : Except String Nat :=
  need token.toNat? ("expected a natural number, got " ++ token)

def fields (line : String) : List String :=
  (((line.splitOn ";").head!).splitToList Char.isWhitespace).filter (!·.isEmpty)

def Model.sortWidth (m : Model) (token : String) : Except String Nat := do
  let id ← natural token
  match m.entries[id]? with
  | some (.sort width) => return width
  | _ => throw ("unknown bit-vector sort " ++ token)

private def Model.node (m : Model) (token : String) : Except String (Ref × Node) := do
  let lit ← need token.toInt? ("invalid node reference " ++ token)
  match m.entries[lit.natAbs]? with
  | some (.node n) => return (⟨lit.natAbs, n.width, lit < 0⟩, n)
  | _ => throw ("unknown or forward node reference " ++ token)

def Model.ref (m : Model) (token : String) : Except String Ref :=
  Prod.fst <$> m.node token

def expect (cond : Bool) (error : String) : Except String Unit :=
  if cond then pure () else throw error

/-- Each record can have a single symbol after its operands. -/
def operands (count : Nat) (tokens : List String) : Except String (List String) :=
  if tokens.length == count || tokens.length == count + 1 then pure (tokens.take count)
  else throw "wrong operand count"

private def literal (op token : String) (width : Nat) : Except String Nat := do
  if op == "constd" then
    let n ← need token.toInt? "invalid decimal literal"
    expect (n >= -(Int.ofNat (2 ^ (width - 1))) && n < Int.ofNat (2 ^ width))
      "decimal literal out of range"
    return (n % Int.ofNat (2 ^ width)).toNat
  let radix := if op == "consth" then 16 else 2
  if radix == 2 then
    expect (token.length == width) "binary literal width does not match its sort"
  let n ← token.toList.foldlM (init := 0) fun value c => do
    let c := c.toLower
    let digit := if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
      else if 'a' ≤ c && c ≤ 'f' then 10 + c.toNat - 'a'.toNat else radix
    expect (digit < radix) "invalid literal digit"
    return value * radix + digit
  expect (n < 2 ^ width) "literal out of range"
  return n

private def parseExpr (m : Model) (op : String) (width : Nat) (args : List String) :
    Except String Expr := do
  match op with
  | "zero" | "one" | "ones" =>
    let _ ← operands 0 args
    return .literal (if op == "zero" then 0 else if op == "one" then 1 else 2 ^ width - 1)
  | "const" | "constd" | "consth" =>
    let [a] ← operands 1 args | throw "expected a literal"
    return .literal (← literal op a width)
  | "not" | "neg" | "redor" | "redand" =>
    let [a] ← operands 1 args | throw "expected a unary operand"
    let x ← m.ref a
    let expected := if op == "redor" || op == "redand" then 1 else x.width
    expect (width == expected) "unary result width mismatch"
    return .unary op x
  | "and" | "or" | "xor" | "add" | "sub" | "mul" | "sll" | "srl" | "sra" | "udiv" | "urem" | "sdiv" | "srem"
  | "concat" | "eq" | "neq" | "ult" | "ulte" | "ugt" | "ugte" | "slt" | "sgte" =>
    let [a, b] ← operands 2 args | throw "expected two operands"
    let x ← m.ref a
    let y ← m.ref b
    if op == "concat" then
      expect (width == x.width + y.width) "concatenation width mismatch"
    else
      expect (x.width == y.width) "binary operand widths differ"
      let compare := ["eq", "neq", "ult", "ulte", "ugt", "ugte", "slt", "sgte"].contains op
      expect (width == if compare then 1 else x.width) "binary result width mismatch"
    return .binary op x y
  | "ite" =>
    let [c, a, b] ← operands 3 args | throw "expected three mux operands"
    let cond ← m.ref c
    let yes ← m.ref a
    let no ← m.ref b
    expect (cond.width == 1 && yes.width == width && no.width == width) "mux width mismatch"
    return .mux cond yes no
  | "slice" =>
    let [a, h, l] ← operands 3 args | throw "expected source, high, and low"
    let x ← m.ref a
    let high ← natural h
    let low ← natural l
    expect (low <= high && high < x.width && width == high - low + 1) "slice out of range"
    return .slice x low
  | "uext" | "sext" =>
    let [a, n] ← operands 2 args | throw "expected source and extension width"
    let x ← m.ref a
    expect (width == x.width + (← natural n)) "extension width mismatch"
    return .extend x (op == "sext")
  | _ => throw ("unsupported operation " ++ op)

private def Model.pushExpr (m : Model) (width : Nat) (expr : Expr) : Model :=
  let c := fun (r : Ref) => match m.entries[r.id]? with
    | some (.node n) => r.read <$> n.constant
    | _ => none
  let constant := if expr.references.all (fun r => (c r).isSome)
    then some (expr.eval width (fun r => (c r).getD 0)) else none
  { m with entries := m.entries.push (.node ⟨width, expr, constant⟩) }

private def parseRecord (m : Model) (tokens : List String) : Except String Model := do
  match tokens with
  | "sort" :: "bitvec" :: [w] =>
    let width ← natural w
    expect (width > 0) "zero-width bit vector"
    return { m with entries := m.entries.push (.sort width) }
  | "sort" :: _ => throw "only bit-vector sorts are supported"
  | "bad" :: args | "constraint" :: args | "output" :: args =>
    let [a] ← operands 1 args | throw "expected a signal"
    let r ← m.ref a
    let m := { m with entries := m.entries.push .other }
    match tokens.head! with
    | "bad" =>
      expect (r.width == 1) "bad signal is not Boolean"
      return { m with observations := m.observations.push ⟨args[1]?, r⟩ }
    | "constraint" =>
      expect (r.width == 1) "constraint is not Boolean"
      return { m with constraints := m.constraints.push r }
    | _ => return m
  | op :: sort :: args =>
    let width ← m.sortWidth sort
    match op with
    | "input" =>
      let _ ← operands 0 args
      return { m with entries := m.entries.push (.node ⟨width, .input, none⟩) }
    | "state" =>
      let _ ← operands 0 args
      return { m with
        entries := m.entries.push (.node ⟨width, .state m.registers.size, none⟩)
        registers := m.registers.push ⟨width, none, none⟩ }
    | "init" | "next" =>
      let [s, a] ← operands 2 args | throw "expected register and value"
      let (sref, snode) ← m.node s
      let .state slot := snode.expr | throw "update target is not a register"
      let (vref, vnode) ← m.node a
      expect (!sref.inverted && sref.width == width && vref.width == width) "invalid register update"
      let reg := m.registers[slot]!
      let reg ← if op == "init" then do
        expect reg.init.isNone "duplicate init"
        let value ← need vnode.constant "only constant initialization is supported"
        pure { reg with init := some (vref.read value) }
      else do
        expect reg.next.isNone "duplicate next"
        pure { reg with next := some vref }
      return { m with
        entries := m.entries.push .other
        registers := m.registers.set! slot reg }
    | _ => return m.pushExpr width (← parseExpr m op width args)
  | _ => throw "malformed record"

def parse (text : String) : Except String Model := do
  let mut model : Model := {}
  let mut lineNumber := 0
  for line in text.splitOn "\n" do
    lineNumber := lineNumber + 1
    if let idToken :: record := fields line then
      let result := do
        let id ← natural idToken
        expect (id >= model.entries.size) "non-increasing node identifier"
        let padded := { model with
          entries := model.entries ++ Array.replicate (id - model.entries.size) Entry.other }
        parseRecord padded record
      model ← result.mapError (fun msg => s!"line {lineNumber}: {msg}")
  return model

abbrev Values := Nat → Nat → Nat

def Model.regAt (m : Model) (id : Nat) : Option Register := do
  let .node n ← m.entries[id]? | none
  let .state slot := n.expr | none
  m.registers[slot]?

def Node.equation (n : Node) (value : Nat → Nat) (id : Nat) : Prop :=
  match n.expr with
  | .input | .state _ => True
  | _ => value id = n.expr.eval n.width (fun r => r.read (value r.id))

/-- A relational BTOR2 execution. This keeps the local gate equations
    accessible without symbolically expanding an entire frame. -/
structure Model.WordTrace (m : Model) (v : Values) : Prop where
  node : ∀ t id n, m.entries[id]? = some (.node n) →
    v t id < 2^n.width ∧ n.equation (v t) id
  nextValue : ∀ t id r n, m.regAt id = some r → r.next = some n →
    v (t+1) id = n.read (v t n.id)

structure Bindings where
  nodes : List (Nat × Node)
  regs : List (Nat × Register)
  deriving Lean.ToExpr

def Bindings.fit (b : Bindings) (m : Model) : Bool :=
  b.nodes.all (fun (id, n) => decide (m.entries[id]? = some (.node n))) &&
    b.regs.all (fun (id, r) => decide (m.regAt id = some r))

private theorem checkedBinding {rows : List (Nat × α)} {check : Nat × α → Bool}
    {id : Nat} {value : α} (all : rows.all check = true) (found : rows.lookup id = some value) :
    check (id, value) = true := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  exact List.all_eq_true.mp all _ (by simp)

theorem Bindings.node {b : Bindings} {m : Model} (ok : b.fit m = true)
    (id : Nat) {n : Node} (found : b.nodes.lookup id = some n) :
    m.entries[id]? = some (.node n) :=
  of_decide_eq_true (checkedBinding (Bool.and_eq_true_iff.mp ok).1 found)

theorem Bindings.reg {b : Bindings} {m : Model} (ok : b.fit m = true)
    (id : Nat) {r : Register} (found : b.regs.lookup id = some r) : m.regAt id = some r :=
  of_decide_eq_true (checkedBinding (Bool.and_eq_true_iff.mp ok).2 found)

open Lean in
elab "btor_bindings% " path:str "[" rows:num,* "]" "[" regs:num,* "]" : term => do
  let filename := System.FilePath.mk path.getString
  let m ← IO.ofExcept ((parse (← IO.FS.readFile filename)).mapError fun msg => s!"{filename}: {msg}")
  let nodes ← rows.getElems.mapM fun token => do
    let id := (⟨token⟩ : TSyntax `num).getNat
    let some (Entry.node node) := m.entries[id]? | throwErrorAt token "expected node at {id}"
    pure (id, node)
  let registers ← regs.getElems.mapM fun token => do
    let id := (⟨token⟩ : TSyntax `num).getNat
    let some reg := m.regAt id | throwErrorAt token "expected register at {id}"
    pure (id, reg)
  return toExpr (⟨nodes.toList, registers.toList⟩ : Bindings)

end Hybrid.Btor
