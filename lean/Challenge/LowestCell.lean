/-
Tenth challenge file for `comparator`: the top coefficients of the `h_{x,y,z}` and the lowest
two-sided cell, for every positive weight and in any rank.

Let `D` be the Kazhdan–Lusztig datum of `(W, S, L)` (it exists iff `(W, S, L)` is bounded) and
`N = N_L(W)`, the least bound (`Challenge/Extensions.lean`). Write `Γ(x,y,z)` for the coefficient of
`v^N` in `h_{x,y,z}`, i.e. `(D.h x y z).coeff (nL cs L : ℤ)`.

* `top_coeff_eq`: `Γ(x,y,z)` is the coefficient of `v^N` in `f_{x,y,z}`, and `Γ(x,y,z) ≥ 0`.
* `top_coeff_symm`: `Γ(x,y,z) = Γ(y,z⁻¹,x⁻¹) = Γ(y⁻¹,x⁻¹,z⁻¹)`.
* `top_coeff_ne_zero`: if `Γ(x,y,z) ≠ 0`, then `a(x) = a(y) = a(z) = N`, `x ∼_R z`, `y ∼_L z`
  and `x ∼_L y⁻¹`.
* `lowest_left_cell`: for the longest element `w₀` of a finite `W_J` with `L(w₀) = N`, the left
  cell of `w₀` is `{x w₀ | x without right descents in J}`.
* `lowest_two_sided_cell`: `w₀ ≤_LR w` for every `w`, so the two-sided cell of `w₀` is the lowest
  one, and it contains every `z` with `a(z) = N`.

For `L = ℓ` these are N. Xi's results (*Lusztig's a-function for Coxeter groups with complete
graphs*, 1.4, Theorem 1.5, Corollary 1.6), which assume Lusztig's sharp bound; Chen–Hu report
that X. Xie generalized them to general weights. The proofs here follow Xi's argument for general
`L`, with the sharp bound proved in this repository.

The statements depend on `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Conjecture.lean`
(parabolic subgroups, longest elements, `N_L(W)`) and `LusztigBound/Defs/Cells.lean` (the
Kazhdan–Lusztig datum, the preorders and cells). `Solution/LowestCell.lean` must prove the very
same statements.
-/
import LusztigBound.Defs.Cells
import LusztigBound.Defs.Conjecture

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
      0 ≤ (D.h x y z).coeff (LusztigBound.nL cs L : ℤ) := by
  sorry

/-- **(2)** `Γ(x,y,z) = Γ(y,z⁻¹,x⁻¹) = Γ(y⁻¹,x⁻¹,z⁻¹)`. -/
theorem LusztigBound.top_coeff_symm {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (D : LusztigBound.KLData hb)
    (x y z : W) :
    (D.h x y z).coeff (LusztigBound.nL cs L : ℤ) =
        (D.h y z⁻¹ x⁻¹).coeff (LusztigBound.nL cs L : ℤ) ∧
      (D.h x y z).coeff (LusztigBound.nL cs L : ℤ) =
        (D.h y⁻¹ x⁻¹ z⁻¹).coeff (LusztigBound.nL cs L : ℤ) := by
  sorry

/-- **(3)** If `Γ(x,y,z) ≠ 0`, then `a(x) = a(y) = a(z) = N_L(W)`, `x ∼_R z`, `y ∼_L z` and
`x ∼_L y⁻¹`. -/
theorem LusztigBound.top_coeff_ne_zero {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {x y z : W}
    (h : (D.h x y z).coeff (LusztigBound.nL cs L : ℤ) ≠ 0) :
    D.a x = LusztigBound.nL cs L ∧ D.a y = LusztigBound.nL cs L ∧ D.a z = LusztigBound.nL cs L ∧
      D.eqvR x z ∧ D.eqvL y z ∧ D.eqvL x y⁻¹ := by
  sorry

/-- **(4)** Let `w₀` be the longest element of a finite `W_J` with `L(w₀) = N_L(W)`. Then
`u ∼_L w₀` iff `u = x w₀` with `x` without right descents in `J` (so `ℓ(u) = ℓ(x) + ℓ(w₀)`). -/
theorem LusztigBound.lowest_left_cell {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (D : LusztigBound.KLData hb)
    {J : Set B} {w₀ : W} (hw₀ : LusztigBound.IsLongest cs J w₀)
    (hN : L w₀ = LusztigBound.nL cs L) (u : W) :
    D.eqvL u w₀ ↔ ∃ x : W, (∀ i ∈ J, ¬cs.IsRightDescent x i) ∧ u = x * w₀ := by
  sorry

/-- **(5)** With `w₀` as in (4): `w₀ ≤_LR w` for every `w ∈ W`, so the two-sided cell of `w₀` is
the lowest two-sided cell; and every `z` with `a(z) = N_L(W)` lies in it. -/
theorem LusztigBound.lowest_two_sided_cell {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {J : Set B} {w₀ : W} (hw₀ : LusztigBound.IsLongest cs J w₀)
    (hN : L w₀ = LusztigBound.nL cs L) :
    (∀ w : W, D.leLR w₀ w) ∧ ∀ z : W, D.a z = LusztigBound.nL cs L → D.eqvLR z w₀ := by
  sorry
