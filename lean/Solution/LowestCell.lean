/-
Solution file for `comparator`: the statements of `Challenge/LowestCell.lean`, proved in
`LusztigBound/Extensions/LowestCell.lean`.
-/
import LusztigBound.Extensions.LowestCell

open scoped LaurentPolynomial

universe u v w

/-- **(1)** The coefficient of `v^{N_L(W)}` in `h_{x,y,z}` is that of `f_{x,y,z}`, and it is
`≥ 0`. -/
theorem LusztigBound.top_coeff_eq {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (D : LusztigBound.KLData hb)
    (x y z : W) :
    (D.h x y z).coeff (LusztigBound.nL cs L : ℤ) =
        (hb.structConst x y z).coeff (LusztigBound.nL cs L : ℤ) ∧
      0 ≤ (D.h x y z).coeff (LusztigBound.nL cs L : ℤ) :=
  D.top_coeff_eq x y z

/-- **(2)** `Γ(x,y,z) = Γ(y,z⁻¹,x⁻¹) = Γ(y⁻¹,x⁻¹,z⁻¹)`. -/
theorem LusztigBound.top_coeff_symm {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (D : LusztigBound.KLData hb)
    (x y z : W) :
    (D.h x y z).coeff (LusztigBound.nL cs L : ℤ) =
        (D.h y z⁻¹ x⁻¹).coeff (LusztigBound.nL cs L : ℤ) ∧
      (D.h x y z).coeff (LusztigBound.nL cs L : ℤ) =
        (D.h y⁻¹ x⁻¹ z⁻¹).coeff (LusztigBound.nL cs L : ℤ) :=
  D.top_coeff_symm x y z

/-- **(3)** If `Γ(x,y,z) ≠ 0`, then `a(x) = a(y) = a(z) = N_L(W)`, `x ∼_R z`, `y ∼_L z` and
`x ∼_L y⁻¹`. -/
theorem LusztigBound.top_coeff_ne_zero {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {x y z : W}
    (h : (D.h x y z).coeff (LusztigBound.nL cs L : ℤ) ≠ 0) :
    D.a x = LusztigBound.nL cs L ∧ D.a y = LusztigBound.nL cs L ∧ D.a z = LusztigBound.nL cs L ∧
      D.eqvR x z ∧ D.eqvL y z ∧ D.eqvL x y⁻¹ :=
  D.top_coeff_ne_zero h

/-- **(4)** Let `w₀` be the longest element of a finite `W_J` with `L(w₀) = N_L(W)`. Then
`u ∼_L w₀` iff `u = x w₀` with `x` without right descents in `J` (so `ℓ(u) = ℓ(x) + ℓ(w₀)`). -/
theorem LusztigBound.lowest_left_cell {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (D : LusztigBound.KLData hb)
    {J : Set B} {w₀ : W} (hw₀ : LusztigBound.IsLongest cs J w₀)
    (hN : L w₀ = LusztigBound.nL cs L) (u : W) :
    D.eqvL u w₀ ↔ ∃ x : W, (∀ i ∈ J, ¬cs.IsRightDescent x i) ∧ u = x * w₀ :=
  D.lowest_left_cell hw₀ hN u

/-- **(5)** With `w₀` as in (4): `w₀ ≤_LR w` for every `w ∈ W`, so the two-sided cell of `w₀` is
the lowest two-sided cell; and every `z` with `a(z) = N_L(W)` lies in it. -/
theorem LusztigBound.lowest_two_sided_cell {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {J : Set B} {w₀ : W} (hw₀ : LusztigBound.IsLongest cs J w₀)
    (hN : L w₀ = LusztigBound.nL cs L) :
    (∀ w : W, D.leLR w₀ w) ∧ ∀ z : W, D.a z = LusztigBound.nL cs L → D.eqvLR z w₀ :=
  D.lowest_two_sided_cell hw₀ hN
