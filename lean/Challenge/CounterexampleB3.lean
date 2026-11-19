/-
Twelfth challenge file for `comparator`: the statement `P̃₌` (Lusztig's auxiliary statement `P̃`
with the additional hypothesis `a(z') = a(z)`) fails for the Coxeter group of type `B₃` with
weights `L(s₀) = L(s₁) = 1`, `L(s₂) = 2`.

Let `(W, S)` be of type `B₃` (Mathlib's `CoxeterMatrix.B 3`: `S = {s₀, s₁, s₂}`,
`m(s₀, s₁) = 3`, `m(s₁, s₂) = 4`, `m(s₀, s₂) = 2`), write `u = s₀`, `s = s₁`, `t = s₂`, and let
`L(u) = L(s) = 1`, `L(t) = 2`.

* `exists_weightFunction_B₃`: such a weight function exists.
* `nonempty_klData_B₃`: every Hecke algebra of `B₃` has its Kazhdan–Lusztig datum.
* `ptildeEq_of_ptilde`: in any weighted Coxeter group, `P̃` implies `P̃₌`.
* `aFun_values_B₃`: the **a**-function takes its values in `{0, 1, 2, 3, 6, 7, 12}`.
* `ptildeEq_witness_B₃`: for `x = stsus`, `y = sust`, `z = stu`, `z' = tstu` one has
  `a(z) = a(z') = 3`, `γ_{x,y,z⁻¹} = 1`, `z' ←_L z`, `z ∼_L z'`, and `h_{x',y,z'} = 0` for
  every `x'`.
* `not_ptildeEq_B₃`: so `P̃₌` (`KLData.PtildeEq`), and hence `P̃`, does not hold.

The statements hold for every group `W` with a Coxeter system of type `B₃`, every such weight
function, every Hecke algebra `H` and its Kazhdan–Lusztig datum `D`; the first two make them
non-vacuous.

The statements depend on `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Cells.lean` (the
Kazhdan–Lusztig datum, the preorders and `P̃`) and `LusztigBound/Defs/PtildeEq.lean` (`P̃₌`).
`Solution/CounterexampleB3.lean` must prove the very same statements.
-/
import LusztigBound.Defs.PtildeEq

open scoped LaurentPolynomial

universe u v w

/-- Weights `L(s₀) = L(s₁) = 1`, `L(s₂) = 2` on `B₃` exist. -/
theorem LusztigBound.exists_weightFunction_B₃ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 3) W) :
    ∃ L : LusztigBound.WeightFunction cs,
      L (cs.simple 0) = 1 ∧ L (cs.simple 1) = 1 ∧ L (cs.simple 2) = 2 := by
  sorry

/-- Every Hecke algebra of `B₃` (for any weights) has its Kazhdan–Lusztig datum. -/
theorem LusztigBound.nonempty_klData_B₃ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 3) W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    Nonempty (LusztigBound.KLData hb) := by
  sorry

/-- `P̃` implies `P̃₌`, for every weighted Coxeter group. -/
theorem LusztigBound.ptildeEq_of_ptilde {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.Ptilde → D.PtildeEq := by
  sorry

/-- The **a**-function of `B₃` with `L(s₀) = L(s₁) = 1`, `L(s₂) = 2` takes its values in
`{0, 1, 2, 3, 6, 7, 12}`. -/
theorem LusztigBound.aFun_values_B₃ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 3) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 1) (hL₂ : L (cs.simple 2) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    ∀ w : W, D.a w ∈ ({0, 1, 2, 3, 6, 7, 12} : Finset ℕ) := by
  sorry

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
        (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0) = 0 := by
  sorry

/-- **`P̃₌` fails** for `B₃` with `L(s₀) = L(s₁) = 1`, `L(s₂) = 2`. -/
theorem LusztigBound.not_ptildeEq_B₃ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 3) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 1) (hL₂ : L (cs.simple 2) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    ¬D.PtildeEq := by
  sorry
