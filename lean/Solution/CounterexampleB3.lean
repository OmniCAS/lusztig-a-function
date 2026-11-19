/-
Solution file for `comparator`: the statements of `Challenge/CounterexampleB3.lean`, proved in
`LusztigBound/Compute/B3.lean` (with the generic machinery of `LusztigBound/Compute/Hecke.lean`).
-/
import LusztigBound.Compute.B3

open scoped LaurentPolynomial

universe u v w

/-- Weights `L(s₀) = L(s₁) = 1`, `L(s₂) = 2` on `B₃` exist. -/
theorem LusztigBound.exists_weightFunction_B₃ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 3) W) :
    ∃ L : LusztigBound.WeightFunction cs,
      L (cs.simple 0) = 1 ∧ L (cs.simple 1) = 1 ∧ L (cs.simple 2) = 2 :=
  ⟨LusztigBound.Compute.B3.weight cs, LusztigBound.Compute.B3.weight_simple cs 0,
    LusztigBound.Compute.B3.weight_simple cs 1, LusztigBound.Compute.B3.weight_simple cs 2⟩

/-- Every Hecke algebra of `B₃` (for any weights) has its Kazhdan–Lusztig datum. -/
theorem LusztigBound.nonempty_klData_B₃ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 3) W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    Nonempty (LusztigBound.KLData hb) :=
  LusztigBound.nonempty_klData hb

/-- `P̃` implies `P̃₌`, for every weighted Coxeter group. -/
theorem LusztigBound.ptildeEq_of_ptilde {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.Ptilde → D.PtildeEq :=
  D.ptildeEq_of_ptilde

/-- The **a**-function of `B₃` with `L(s₀) = L(s₁) = 1`, `L(s₂) = 2` takes its values in
`{0, 1, 2, 3, 6, 7, 12}`. -/
theorem LusztigBound.aFun_values_B₃ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 3) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 1) (hL₂ : L (cs.simple 2) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    ∀ w : W, D.a w ∈ ({0, 1, 2, 3, 6, 7, 12} : Finset ℕ) :=
  LusztigBound.Compute.B3.aFun_mem cs hL₀ hL₁ hL₂ hb D

/-- The instance `x = stsus`, `y = sust`, `z = stu`, `z' = tstu` of `P̃₌` for `B₃` with
`L(u) = L(s) = 1`, `L(t) = 2` (`u = s₀`, `s = s₁`, `t = s₂`): the hypotheses of `P̃₌` hold, and
`h_{x',y,z'}` is zero for every `x'`. -/
theorem LusztigBound.ptildeEq_witness_B₃ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 3) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 1) (hL₂ : L (cs.simple 2) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.a (cs.simple 1 * cs.simple 2 * cs.simple 0) = 3 ∧
      D.a (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0) = 3 ∧
      D.gamma (cs.simple 1 * cs.simple 2 * cs.simple 1 * cs.simple 0 * cs.simple 1)
        (cs.simple 1 * cs.simple 0 * cs.simple 1 * cs.simple 2)
        (cs.simple 1 * cs.simple 2 * cs.simple 0)⁻¹ = 1 ∧
      D.arrowL (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0)
        (cs.simple 1 * cs.simple 2 * cs.simple 0) ∧
      D.eqvL (cs.simple 1 * cs.simple 2 * cs.simple 0)
        (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0) ∧
      ∀ x' : W, D.h x' (cs.simple 1 * cs.simple 0 * cs.simple 1 * cs.simple 2)
        (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0) = 0 :=
  LusztigBound.Compute.B3.ptildeEq_witness cs hL₀ hL₁ hL₂ hb D

/-- **`P̃₌` fails** for `B₃` with `L(s₀) = L(s₁) = 1`, `L(s₂) = 2`. -/
theorem LusztigBound.not_ptildeEq_B₃ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 3) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 1) (hL₂ : L (cs.simple 2) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    ¬D.PtildeEq :=
  LusztigBound.Compute.B3.not_ptildeEq cs hL₀ hL₁ hL₂ hb D
