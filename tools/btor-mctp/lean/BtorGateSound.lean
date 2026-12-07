import BtorGates

namespace Hybrid.Btor

open Std.Tactic.BVDecide

set_option linter.unusedSimpArgs false

private theorem eval_eqWord_nat (a : BVExpr.Assignment) (x y : BVExpr w) :
    (eqWord x y).eval a = ((x.eval a).toNat == (y.eval a).toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [eval_eqWord, beq_iff_eq, BitVec.toNat_eq]

private theorem wordBit_eq_one (a : BVExpr.Assignment) (x : BVExpr w) (h : w = 1) :
    (wordBit x 0).eval a = ((x.eval a).toNat == 1) := by
  subst w
  have bound := (x.eval a).isLt
  have vals : (x.eval a).toNat = 0 ∨ (x.eval a).toNat = 1 := by omega
  rcases vals with h | h <;> simp [BitVec.getLsbD, h]

private theorem eval_sltWord (a : BVExpr.Assignment) (x y : BVExpr w) :
    (sltWord x y).eval a = decide ((x.eval a).toInt < (y.eval a).toInt) := by
  change (((x.eval a).getLsbD (w-1) ^^ (y.eval a).getLsbD (w-1)) ^^
    (x.eval a).ult (y.eval a)) = _
  have top (z : BitVec w) : z.getLsbD (w-1) = z.msb := by
    by_cases h : w = 0
    · subst w
      simp [BitVec.msb, BitVec.getMsbD]
    · simp [BitVec.msb, BitVec.getMsbD, h, Nat.zero_lt_of_ne_zero h]
  have diff (p q : Bool) : (p ^^ q) = (p != q) := by cases p <;> cases q <;> rfl
  rw [top, top, diff ((x.eval a).msb) ((y.eval a).msb), ← BitVec.slt_eq_ult]
  rfl

private theorem compareWord_sound (a : BVExpr.Assignment) (w : Nat) (op : String)
    (x y : BVExpr w) (v : Formula) (h : compareWord op x y = some v) :
    (if v.eval a then 1 else 0) =
      (Expr.binary op ⟨0,w,false⟩ ⟨1,w,false⟩).eval 1
        (fun r => if r.id = 0 then (x.eval a).toNat else (y.eval a).toNat) := by
  unfold compareWord at h
  split at h <;> cases h
  · simp [Expr.eval, BitVec.toNat_eq]
  · simp [Expr.eval, BitVec.toNat_eq]
  · simp [Expr.eval, BitVec.ult_eq_decide]
  · simp [Expr.eval, BitVec.ult_eq_decide, Nat.not_lt]
  · simp [Expr.eval, BitVec.ult_eq_decide]
  · simp [Expr.eval, BitVec.ult_eq_decide, Nat.not_lt]
  · simp [Expr.eval, eval_sltWord]
  · simp [Expr.eval, eval_sltWord, Int.not_lt]

private theorem eval_negateIfNegative (a : BVExpr.Assignment) (sign value : BVExpr w) :
    (negateIfNegative sign value).eval a =
      if (sign.eval a).msb then -(value.eval a) else value.eval a := by
  have hm : (BVExpr.replicate w (.extract (w-1) 1 sign) (by simp : w = 1*w)).eval a =
      (if (sign.eval a).msb then BitVec.allOnes w else 0) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases hs : (sign.eval a).msb <;>
      simp [eval_replicate_cast, BitVec.getLsbD_replicate, BitVec.getLsbD_extractLsb',
        ← BitVec.msb_eq_getLsbD_last, Nat.mod_one, hi, hs]
  cases hs : (sign.eval a).msb <;> simp [negateIfNegative, hm, hs]

private theorem eval_signedRemainder (a : BVExpr.Assignment) (x y : BVExpr w) :
    (signedRemainder x y).eval a = (x.eval a).srem (y.eval a) := by
  cases hx : (x.eval a).msb <;> cases hy : (y.eval a).msb <;>
    simp [signedRemainder, eval_negateIfNegative, BitVec.srem_eq, hx, hy]

private theorem eval_signedQuotient (a : BVExpr.Assignment) (out x y : BVExpr w) :
    (signedQuotient out x y).eval a = (out.eval a == (x.eval a).smtSDiv (y.eval a)) := by
  by_cases zero : y.eval a = 0#w
  · cases hx : (x.eval a).msb <;>
      simp [signedQuotient, BVLogicalExpr.eval_ite, zero, BitVec.slt_zero_iff_msb_cond,
        ← BitVec.msb_eq_getLsbD_last, hx]
  · have nz : -(y.eval a) ≠ 0#w := by simpa using zero
    have bz : (y.eval a == 0#w) = false := beq_eq_false_iff_ne.mpr zero
    cases hx : (x.eval a).msb <;> cases hy : (y.eval a).msb <;>
      simp [signedQuotient, BVLogicalExpr.eval_ite, eval_negateIfNegative,
        BitVec.smtSDiv_eq, BitVec.smtUDiv, zero, nz, bz, hx, hy]

private theorem binaryWord_sound (a : BVExpr.Assignment) (w : Nat) (op : String)
    (x y v : BVExpr w) (h : binaryWord op x y = some v) :
    (v.eval a).toNat =
      (Expr.binary op ⟨0,w,false⟩ ⟨1,w,false⟩).eval w
        (fun r => if r.id = 0 then (x.eval a).toNat else (y.eval a).toNat) := by
  unfold binaryWord at h
  split at h <;> cases h
  · simp [Expr.eval]
  · simp [Expr.eval]
  · simp [Expr.eval]
  · simp [Expr.eval, mask]
  · simp [Expr.eval, mask, BitVec.add_neg_eq_sub]
    have := (y.eval a).isLt
    congr 1
    omega
  · simp [Expr.eval, mask]
  · rw [BVExpr.eval_shiftLeft, BitVec.shiftLeft_eq']
    by_cases enough : w ≤ (y.eval a).toNat
    · rw [BitVec.shiftLeft_eq_zero enough]
      simp [Expr.eval, enough]
    · simp [Expr.eval, enough, mask]
  · rw [BVExpr.eval_shiftRight, BitVec.ushiftRight_eq']
    by_cases enough : w ≤ (y.eval a).toNat
    · rw [BitVec.ushiftRight_eq_zero enough]
      simp [Expr.eval, enough]
    · simp [Expr.eval, enough]
  · simp [Expr.eval, BitVec.sshiftRight_eq']
  · simp [Expr.eval, BitVec.toNat_umod]
  · simp [Expr.eval, eval_signedRemainder]

private theorem extendWord_sound (a : BVExpr.Assignment) (x : BVExpr u) (w : Nat)
    (pos : u ≠ 0) (bound : u ≤ w) (sign : Bool) :
    ((if sign then signPad x w else zeroPad x w).eval a).toNat =
      (if sign && (x.eval a).toNat >= 2^(u-1)
        then (x.eval a).toNat + (2^w - 2^u)
        else (x.eval a).toNat) := by
  cases sign
  · simp [eval_zeroPad, BitVec.toNat_setWidth_of_le bound]
  · rw [ite_eq_left rfl, eval_signPad a x w (Nat.zero_lt_of_ne_zero pos), BitVec.toNat_signExtend,
      BitVec.msb_eq_decide, BitVec.toNat_setWidth_of_le bound]
    by_cases high : 2^(u-1) ≤ (x.eval a).toNat <;> simp [high]

private theorem Nat.flagInject {x y : Bool}
    (h : (if x then (1:Nat) else 0) = (if y then 1 else 0)) : x = y := by
  cases x <;> cases y <;> simp_all

private theorem bit_equiv_from_nat (a : BVExpr.Assignment) (out : BVExpr w) (v : Formula) (w1 : w = 1)
    (value : (out.eval a).toNat = (if v.eval a then 1 else 0)) :
    (equiv (wordBit out) v).eval a = true := by
  rw [eval_equiv, wordBit_eq_one _ _ w1, value]
  cases v.eval a <;> decide

/-- Every legal interpretation of a BTOR2 row satisfies the emitted
    bit-vector equation. No fact about rIC3's representation is used. -/
theorem Node.formula_sound (n : Node) (a : BVExpr.Assignment)
    (value : Nat → Nat) (id : Nat) (out : BVExpr n.width)
    (ref : (r : Ref) → BVExpr r.width) {f : Formula}
    (converted : n.formula out ref = some f)
    (equation : n.equation value id)
    (actual : (out.eval a).toNat = value id)
    (reads : ∀ r ∈ n.expr.references, ((ref r).eval a).toNat = r.read (value r.id)) :
    f.eval a = true := by
  obtain ⟨w, e, c⟩ := n
  cases e with
  | input | state =>
    simp [Node.formula] at converted
    simp [← converted]
  | literal x =>
    simp [Node.formula] at converted
    rw [← converted, eval_eqWord_nat, actual, eval_wordConst]
    have eq : value id = x := equation
    have range : x < 2^w := by rw [← eq, ← actual]; exact (out.eval a).isLt
    simp [eq, Nat.mod_eq_of_lt range]
  | slice r lo =>
    simp [Node.formula] at converted
    have hv : value id = mask w (r.read (value r.id) >>> lo) := equation
    have hr := reads r (by simp [Expr.references])
    rw [← converted, eval_eqWord_nat, actual, hv, BVExpr.eval_extract]
    simp [BitVec.extractLsb', mask, hr]
  | extend r sign =>
    simp only [Node.formula] at converted
    split at converted <;> try contradiction
    rename_i pos
    split at converted <;> try contradiction
    rename_i le
    cases converted
    have hr := reads r (by simp [Expr.references])
    have eq : value id =
        (if sign && r.read (value r.id) ≥ 2^(r.width-1)
         then r.read (value r.id) + (2^w-2^r.width) else r.read (value r.id)) := equation
    rw [eval_eqWord_nat, actual, extendWord_sound _ _ _ pos le, hr, eq]
    simp
  | mux cond x y =>
    simp only [Node.formula] at converted
    split at converted <;> try contradiction
    split at converted <;> try contradiction
    split at converted <;> try contradiction
    rename_i wc
    cases converted
    have condValue := reads cond (by simp [Expr.references])
    have xValue := reads x (by simp [Expr.references])
    have yValue := reads y (by simp [Expr.references])
    have eq : value id = if cond.read (value cond.id) == 1 then x.read (value x.id) else y.read (value y.id) := equation
    rw [BVLogicalExpr.eval_ite, wordBit_eq_one _ _ wc, condValue]
    cases h : (cond.read (value cond.id) == 1) <;>
      simp only [h, Bool.cond_false, Bool.cond_true, eval_eqWord_nat, actual, eq, eval_retag, xValue, yValue,
        ite_false, ite_true, Bool.false_eq_true, beq_self_eq_true]
  | unary op r =>
    simp only [Node.formula] at converted
    have read := reads r (by simp [Expr.references])
    split at converted
    next kind =>
      split at converted <;> try contradiction
      cases converted
      simp only [Bool.or_eq_true, beq_iff_eq] at kind
      rcases kind with rfl | rfl
      · have eq : value id = 2^w - 1 - r.read (value r.id) := equation
        rw [eval_eqWord_nat, actual, eq]
        simp [read]
      · have eq : value id = mask w (2^w - r.read (value r.id)) := equation
        rw [eval_eqWord_nat, actual, eq]
        simp [BitVec.toNat_neg, read, mask]
    next neither =>
      split at converted <;> try contradiction
      rename_i w1
      split at converted
      next isOr =>
        have opIs : op = "redor" := beq_iff_eq.mp isOr
        subst op
        cases converted
        apply bit_equiv_from_nat _ _ _ w1
        simp only [actual, BVLogicalExpr.eval_not, eval_eqWord_nat, eval_wordConst, BitVec.toNat_ofNat,
          Nat.zero_mod, read]
        have eq : value id = if r.read (value r.id) == 0 then 0 else 1 := equation
        rw [eq]
        cases r.read (value r.id) == 0 <;> rfl
      next notOr =>
        split at converted <;> try contradiction
        rename_i isAnd
        have opIs : op = "redand" := beq_iff_eq.mp isAnd
        subst op
        cases converted
        apply bit_equiv_from_nat _ _ _ w1
        have bound : 2^r.width-1 < 2^r.width := by have := Nat.two_pow_pos r.width; omega
        have eq : value id = if r.read (value r.id) == 2^r.width-1 then 1 else 0 := equation
        rw [actual, eval_eqWord_nat]
        simp [read, Nat.mod_eq_of_lt bound, eq]
  | binary op l r =>
    simp only [Node.formula] at converted
    have lValue := reads l (by simp [Expr.references])
    have rValue := reads r (by simp [Expr.references])
    split at converted
    next concat =>
      have opIs : op = "concat" := beq_iff_eq.mp concat
      subst op
      split at converted <;> try contradiction
      cases converted
      have eq : value id = (l.read (value l.id) <<< r.width) ||| r.read (value r.id) := equation
      rw [eval_eqWord_nat, actual, eq, eval_append_cast]
      simp [BitVec.toNat_append, lValue, rValue]
    next notConcat =>
      split at converted <;> try contradiction
      rename_i aligned
      split at converted
      next comparison meaning =>
        split at converted <;> try contradiction
        rename_i w1
        cases converted
        apply bit_equiv_from_nat _ _ _ w1
        rw [actual, compareWord_sound _ _ _ _ _ _ meaning, lValue, eval_retag, rValue]
        cases l
        cases r
        simp only [Ref.width] at aligned
        subst_vars
        simpa [Node.equation, Expr.eval] using equation
      next noComparison =>
        split at converted <;> try contradiction
        rename_i lw
        split at converted
        next div =>
          have opIs : op = "udiv" := beq_iff_eq.mp div
          subst op
          cases converted
          have high : 2^w-1 < 2^w := by have := Nat.two_pow_pos w; omega
          have eq : value id = if r.read (value r.id) == 0 then 2^w-1
              else l.read (value l.id) / r.read (value r.id) := equation
          rw [BVLogicalExpr.eval_ite]
          simp only [eval_eqWord_nat, eval_retag, rValue, lValue, eval_wordConst, BitVec.toNat_ofNat,
            Nat.zero_mod, Nat.mod_eq_of_lt high, BVExpr.eval_bin, BVBinOp.eval_udiv, BitVec.toNat_udiv,
            actual, eq]
          cases r.read (value r.id) == 0 <;> simp
        next notDiv =>
          split at converted
          next signedDiv =>
            have opIs : op = "sdiv" := beq_iff_eq.mp signedDiv
            subst op
            cases converted
            rw [eval_signedQuotient, beq_iff_eq]
            apply BitVec.eq_of_toNat_eq
            have recover (v : BVExpr w) (n : Nat) (h : (v.eval a).toNat = n) :
                BitVec.ofNat w n = v.eval a := by
              rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            have left := recover (retag lw (ref l)) _ (by simpa only [eval_retag] using lValue)
            have right := recover (retag lw (retag aligned (ref r))) _ (by simpa only [eval_retag] using rValue)
            have eq : value id = ((BitVec.ofNat w (l.read (value l.id))).smtSDiv
                (BitVec.ofNat w (r.read (value r.id)))).toNat := equation
            rw [actual, eq, left, right]
          next other =>
            cases fValue : binaryWord op (retag lw (ref l)) (retag lw (retag aligned (ref r))) with
            | none => simp [fValue] at converted
            | some word =>
              simp [fValue] at converted
              subst f
              rw [eval_eqWord_nat, actual, binaryWord_sound _ _ _ _ _ _ fValue]
              simp only [eval_retag, rValue, lValue, beq_iff_eq]
              cases l
              cases r
              simp only [Ref.width] at aligned lw
              subst_vars
              simpa [Node.equation, Expr.eval] using equation

end Hybrid.Btor
