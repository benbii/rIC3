import Btor
import Std.Tactic.BVDecide

namespace Hybrid.Btor

open Std.Tactic.BVDecide

abbrev Formula := BVLogicalExpr

def atom (p : BVPred) : Formula := .literal p
def eqWord (x y : BVExpr w) : Formula := atom (.bin x .eq y)
def ultWord (x y : BVExpr w) : Formula := atom (.bin x .ult y)
def wordBit (x : BVExpr w) (k : Nat := 0) : Formula := atom (.getLsbD x k)
def sltWord (x y : BVExpr w) : Formula :=
  .gate .xor (.gate .xor (wordBit x (w-1)) (wordBit y (w-1))) (ultWord x y)
def both (x y : Formula) : Formula := .gate .and x y
def either (x y : Formula) : Formula := .gate .or x y
def equiv (x y : Formula) : Formula := .gate .beq x y

@[simp] theorem eval_eqWord (a : BVExpr.Assignment) (x y : BVExpr w) :
    (eqWord x y).eval a = (x.eval a == y.eval a) := rfl

@[simp] theorem eval_ultWord (a : BVExpr.Assignment) (x y : BVExpr w) :
    (ultWord x y).eval a = (x.eval a).ult (y.eval a) := rfl

@[simp] theorem eval_wordBit (a : BVExpr.Assignment) (x : BVExpr w) (k : Nat) :
    (wordBit x k).eval a = (x.eval a).getLsbD k := rfl

@[simp] theorem eval_both (a : BVExpr.Assignment) (x y : Formula) :
    (both x y).eval a = (x.eval a && y.eval a) := rfl

@[simp] theorem eval_either (a : BVExpr.Assignment) (x y : Formula) :
    (either x y).eval a = (x.eval a || y.eval a) := rfl

@[simp] theorem eval_equiv (a : BVExpr.Assignment) (x y : Formula) :
    (equiv x y).eval a = (x.eval a == y.eval a) := rfl

def wordConst (w x : Nat) : BVExpr w := .const (BitVec.ofNat w x)

@[simp] theorem eval_wordConst (a : BVExpr.Assignment) (w x : Nat) :
    (wordConst w x).eval a = BitVec.ofNat w x := rfl

def retag {u w : Nat} (h : u = w) (x : BVExpr u) : BVExpr w := h ▸ x

@[simp] theorem eval_retag (a : BVExpr.Assignment) (h : u = w) (x : BVExpr u) :
    ((retag h x).eval a).toNat = (x.eval a).toNat := by subst w; rfl

def wordNeg (x : BVExpr w) : BVExpr w :=
  .bin (.un .not x) .add (wordConst w 1)

@[simp] theorem eval_wordNeg (a : BVExpr.Assignment) (x : BVExpr w) :
    (wordNeg x).eval a = -(x.eval a) := by
  simp [wordNeg, BitVec.neg_eq_not_add]

def zeroPad (x : BVExpr u) (w : Nat) : BVExpr w :=
  if h : u ≤ w then .append (wordConst (w-u) 0) x (by omega)
  else .extract 0 w x

def signPad (x : BVExpr u) (w : Nat) : BVExpr w :=
  if h : u ≤ w then
    let pad : BVExpr (w-u) := .replicate (w-u) (.extract (u-1) 1 x) (by simp)
    .append pad x (by omega)
  else .extract 0 w x

theorem eval_append_cast (a : BVExpr.Assignment) (x : BVExpr u) (y : BVExpr v)
    (h : w = u + v) : (BVExpr.append x y h).eval a = (x.eval a ++ y.eval a).cast h.symm := by
  cases h
  rfl

theorem eval_replicate_cast (a : BVExpr.Assignment) (x : BVExpr u)
    (h : w = u * n) : (BVExpr.replicate n x h).eval a = ((x.eval a).replicate n).cast h.symm := by
  cases h
  rfl

theorem eval_zeroPad (a : BVExpr.Assignment) (x : BVExpr u) (w : Nat) :
    (zeroPad x w).eval a = (x.eval a).setWidth w := by
  unfold zeroPad
  split
  · rename_i h
    apply BitVec.eq_of_toNat_eq
    rw [eval_append_cast, BitVec.toNat_cast, BitVec.toNat_append, eval_wordConst, BitVec.toNat_setWidth_of_le h]
    simp
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.extractLsb']

theorem eval_signPad (a : BVExpr.Assignment) (x : BVExpr u) (w : Nat) (pos : 0 < u) :
    (signPad x w).eval a = (x.eval a).signExtend w := by
  unfold signPad
  split
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [eval_append_cast, BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_signExtend]
    by_cases small : k < u
    · simp [small, hk]
    · have top : k-u < w-u := by omega
      simp [small, hk, eval_replicate_cast, top, BitVec.msb, BitVec.getMsbD, Nat.mod_one, pos]
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have small : k < u := by omega
    rw [BVExpr.eval_extract, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend]
    simp [hk, small]

def compareWord (op : String) (x y : BVExpr w) : Option Formula :=
  match op with
  | "eq" => some (eqWord x y)
  | "neq" => some (.not (eqWord x y))
  | "ult" => some (ultWord x y)
  | "ulte" => some (.not (ultWord y x))
  | "ugt" => some (ultWord y x)
  | "ugte" => some (.not (ultWord x y))
  | "slt" => some (sltWord x y)
  | "sgte" => some (.not (sltWord x y))
  | _ => none

/-- Conditional two's-complement negation using the sign bit of another word. -/
def negateIfNegative (sign value : BVExpr w) : BVExpr w :=
  let mask : BVExpr w := .replicate w (.extract (w-1) 1 sign) (by simp)
  .bin (.bin mask .and (wordNeg value)) .or (.bin (.un .not mask) .and value)

def signedRemainder (x y : BVExpr w) : BVExpr w :=
  negateIfNegative x (.bin (negateIfNegative x x) .umod (negateIfNegative y y))

def signedQuotient (out x y : BVExpr w) : Formula :=
  let magnitude := BVExpr.bin (negateIfNegative x x) .udiv (negateIfNegative y y)
  .ite (eqWord y (.const 0))
    (.ite (wordBit x (w-1)) (eqWord out (.const 1)) (eqWord out (.const (BitVec.allOnes w))))
    (eqWord out (negateIfNegative (.bin x .xor y) magnitude))

def binaryWord (op : String) (x y : BVExpr w) : Option (BVExpr w) :=
  match op with
  | "and" => some (.bin x .and y)
  | "or" => some (.bin x .or y)
  | "xor" => some (.bin x .xor y)
  | "add" => some (.bin x .add y)
  | "sub" => some (.bin x .add (wordNeg y))
  | "mul" => some (.bin x .mul y)
  | "sll" => some (.shiftLeft x y)
  | "srl" => some (.shiftRight x y)
  | "sra" => some (.arithShiftRight x y)
  | "urem" => some (.bin x .umod y)
  | "srem" => some (signedRemainder x y)
  | _ => none

/-- Each row is re-encoded from its parsed BTOR2 opcode. The wire on the left
    is symbolic, so every subexpression is shared by its own node ID. -/
def Node.formula (n : Node) (out : BVExpr n.width) (ref : (r : Ref) → BVExpr r.width) :
    Option Formula :=
  match n.expr with
  | .input | .state .. => some (.const true)
  | .literal value => some (eqWord out (wordConst n.width value))
  | .slice a low => some (eqWord out (.extract low n.width (ref a)))
  | .extend a signed =>
    if a.width = 0 then none
    else if a.width ≤ n.width then
      some (eqWord out (if signed then signPad (ref a) n.width else zeroPad (ref a) n.width))
    else none
  | .mux c a b =>
    if hₐ : a.width = n.width then
      if hᵦ : b.width = n.width then
        if c.width = 1 then
          some (.ite (wordBit (ref c)) (eqWord out (retag hₐ (ref a))) (eqWord out (retag hᵦ (ref b))))
        else none
      else none
    else none
  | .unary op a =>
    if op == "not" || op == "neg" then
      if h : a.width = n.width then
        let x := retag h (ref a)
        some (eqWord out (if op == "not" then .un .not x else wordNeg x))
      else none
    else if n.width = 1 then
      if op == "redor" then
        some (equiv (wordBit out) (.not (eqWord (ref a) (wordConst a.width 0))))
      else if op == "redand" then
        some (equiv (wordBit out) (eqWord (ref a) (wordConst a.width (2^a.width-1))))
      else none
    else none
  | .binary op a b =>
    if op == "concat" then
      if h : n.width = a.width + b.width then
        some (eqWord out (.append (ref a) (ref b) h))
      else none
    else if widths : b.width = a.width then
      let x := ref a
      let y := retag widths (ref b)
      if let some comparison := compareWord op x y then
        if n.width = 1 then some (equiv (wordBit out) comparison) else none
      else if h : a.width = n.width then
        let x := retag h x
        let y := retag h y
        if op == "udiv" then
          some (.ite (eqWord y (wordConst n.width 0))
            (eqWord out (wordConst n.width (2^n.width-1)))
            (eqWord out (.bin x .udiv y)))
        else if op == "sdiv" then some (signedQuotient out x y)
        else (binaryWord op x y).map (eqWord out)
      else none
  else none

end Hybrid.Btor
