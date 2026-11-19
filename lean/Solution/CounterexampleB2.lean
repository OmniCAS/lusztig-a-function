/-
Solution file for `comparator`: the statements of `Challenge/CounterexampleB2.lean`, proved in
`LusztigBound/Compute/B2.lean` (with the generic machinery of `LusztigBound/Compute/Hecke.lean`).
-/
import LusztigBound.Compute.B2

open scoped LaurentPolynomial

universe v w

/-- Weights `L(s₀) = 1`, `L(s₁) = 2` on `B₂` exist. -/
theorem LusztigBound.exists_weightFunction_B₂ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) :
    ∃ L : LusztigBound.WeightFunction cs, L (cs.simple 0) = 1 ∧ L (cs.simple 1) = 2 :=
  ⟨LusztigBound.Compute.B2.weight cs, LusztigBound.Compute.B2.weight_simple_zero cs,
    LusztigBound.Compute.B2.weight_simple_one cs⟩

/-- Every Hecke algebra of `B₂` (for any weights) has its Kazhdan–Lusztig datum. -/
theorem LusztigBound.nonempty_klData_B₂ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    Nonempty (LusztigBound.KLData hb) :=
  LusztigBound.nonempty_klData hb

/-- The **a**-function of `B₂` with `L(s) = 1`, `L(t) = 2` on `1, s, t, st, ts, sts, tst, stst`. -/
theorem LusztigBound.aFun_B₂ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.a 1 = 0 ∧ D.a (cs.simple 0) = 1 ∧ D.a (cs.simple 1) = 2 ∧
      D.a (cs.simple 0 * cs.simple 1) = 2 ∧ D.a (cs.simple 1 * cs.simple 0) = 2 ∧
      D.a (cs.simple 0 * cs.simple 1 * cs.simple 0) = 2 ∧
      D.a (cs.simple 1 * cs.simple 0 * cs.simple 1) = 3 ∧
      D.a (cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 1) = 6 :=
  LusztigBound.Compute.B2.aFun cs hL₀ hL₁ hb D

/-- The instance `x = sts`, `y = z = st`, `z' = tst` of `P̃` for `B₂` with `L(s) = 1`,
`L(t) = 2`: the hypotheses of `P̃` hold, its conclusion fails, and `a(z') = a(z) + 1`. -/
theorem LusztigBound.ptilde_witness_B₂ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.a (cs.simple 0 * cs.simple 1) = 2 ∧
      D.a (cs.simple 1 * cs.simple 0 * cs.simple 1) = 3 ∧
      D.gamma (cs.simple 0 * cs.simple 1 * cs.simple 0) (cs.simple 0 * cs.simple 1)
        (cs.simple 0 * cs.simple 1)⁻¹ = 1 ∧
      D.arrowL (cs.simple 1 * cs.simple 0 * cs.simple 1) (cs.simple 0 * cs.simple 1) ∧
      ∀ x' : W, (D.h x' (cs.simple 0 * cs.simple 1)
        (cs.simple 1 * cs.simple 0 * cs.simple 1)).coeff
          (D.a (cs.simple 0 * cs.simple 1) : ℤ) = 0 :=
  LusztigBound.Compute.B2.ptilde_witness cs hL₀ hL₁ hb D

/-- **`P̃` fails** for `B₂` with `L(s₀) = 1`, `L(s₁) = 2`. -/
theorem LusztigBound.not_ptilde_B₂ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    ¬D.Ptilde :=
  LusztigBound.Compute.B2.not_ptilde cs hL₀ hL₁ hb D
