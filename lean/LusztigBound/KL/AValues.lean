/-
The **a**-function of the longest element of a finite Coxeter group
(G. Lusztig, *Hecke algebras with unequal parameters*, Proposition 13.8): if `W` is finite with
longest element `w₀`, then `a(w₀) = L(w₀)` and `a(w) < L(w₀)` for `w ≠ w₀`.

The proof follows the book in a shorter form.

* `degLE_repr_mul_weight`: the coefficient of `T_z` in `c_x c_y` has degree `≤ L(z)` (this is
  the bound `deg f_{x,y,z} ≤ min(L(x), L(y), L(z))` of Lusztig 10.4(c), for `z`).
* `L(z) < L(w₀)` for `z ≠ w₀` (`WeightFunction.lt_of_forall_length_le`).
* `repr_eq_klBasis_repr_of_forall_length_le`: the coefficient of `T_{w₀}` in `X` is the
  coordinate of `X` at `c_{w₀}`, because no `c_z`, `z ≠ w₀`, contains `T_{w₀}`.
* So `c_x c_y - h_{x,y,w₀} c_{w₀}` has all coefficients of degree `< L(w₀)`, and so do its
  coordinates `h_{x,y,z}`, `z ≠ w₀` (`degLE_klStructConst_of_ne_longest`). Hence `a(z) < L(w₀)`
  for `z ≠ w₀`.
* If also `a(w₀) < L(w₀)`, then `L(w₀) - 1` would be a bound; but `v^{L(w₀)}` occurs in
  `f_{w₀,w₀,w₀}` (`coeff_structConst_longest`).
-/
import LusztigBound.KL.Leading

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

variable (cs) in
/-- In a finite Coxeter group with longest element `w₀`, `L(y) < L(w₀)` for `y ≠ w₀`. -/
theorem WeightFunction.lt_of_forall_length_le (L : WeightFunction cs) {w₀ : W}
    (h : ∀ u, cs.length u ≤ cs.length w₀) {y : W} (hy : y ≠ w₀) : L y < L w₀ := by
  have hlen := length_mul_inv_add_of_forall_length_le cs h y
  have h1 := L.map_mul_of_length_add (w₀ * y⁻¹) y (by rw [inv_mul_cancel_right, hlen])
  rw [inv_mul_cancel_right] at h1
  have h2 : 0 < L (w₀ * y⁻¹) := L.pos_of_ne_one fun h' => hy (mul_inv_eq_one.mp h').symm
  have h3 : L.toFun w₀ = L.toFun (w₀ * y⁻¹) + L.toFun y := h1
  show L.toFun y < L.toFun w₀
  have h4 : 0 < L.toFun (w₀ * y⁻¹) := h2
  omega

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-- `deg f_{x,y,z} ≤ L(z)`. -/
theorem degLE_structConst_weight (x y z : W) : DegLE (hb.structConst x y z) (L z : ℤ) := by
  intro k hk
  by_contra hne
  rw [hb.structConst_symm'] at hne
  have h := hb.le_weight_of_coeff_ne_zero hne
  omega

/-- If the coefficients of `X` and `Y` lie in `𝒜_{≤0}`, then the coefficient of `T_z` in `XY`
has degree `≤ L(z)`. -/
theorem degLE_repr_mul_weight {X Y : H} (hX : hb.DegCoeff X 0) (hY : hb.DegCoeff Y 0) (z : W) :
    DegLE (hb.basis.repr (X * Y) z) (L z : ℤ) := by
  rw [hb.repr_mul]
  refine DegLE.sum fun x _ => DegLE.sum fun y _ => ?_
  have h := ((hX x).mul (hY y)).mul (hb.degLE_structConst_weight x y z)
  simpa using h

/-- If `w₀` is the longest element, the coefficient of `T_{w₀}` in `X` is the coordinate of `X`
at `c_{w₀}`. -/
theorem repr_eq_klBasis_repr_of_forall_length_le {w₀ : W}
    (h₀ : ∀ w : W, cs.length w ≤ cs.length w₀) (X : H) :
    hb.basis.repr X w₀ = hb.klBasis.repr X w₀ := by
  have hlow : hb.klEquiv.symm X ∈ hb.low (cs.length w₀ + 1) :=
    hb.mem_low_of_forall fun z _ => Nat.lt_succ_of_le (h₀ z)
  have htop := hb.repr_map_of_mem_low hb.klMap hb.klMap_basis_sub_mem_low hlow (z := w₀) rfl
  rw [RingHom.id_apply, ← hb.klEquiv_apply, LinearEquiv.apply_symm_apply] at htop
  rw [htop, hb.klBasis_repr]

/-- If `w₀` is the longest element and `z ≠ w₀`, then `h_{x,y,z}` has degree `< L(w₀)`. -/
theorem degLE_klStructConst_of_ne_longest {w₀ : W} (h₀ : ∀ w : W, cs.length w ≤ cs.length w₀)
    (x y : W) {z : W} (hz : z ≠ w₀) :
    DegLE (hb.klStructConst x y z) ((L w₀ : ℤ) - 1) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : H, X = hb.kl x * hb.kl y := ⟨_, rfl⟩
  have hXdeg : ∀ u, DegLE (hb.basis.repr X u) (L u : ℤ) := fun u => by
    rw [hX]
    exact hb.degLE_repr_mul_weight (hb.degCoeff_kl x) (hb.degCoeff_kl y) u
  have htop : hb.basis.repr X w₀ = hb.klBasis.repr X w₀ :=
    hb.repr_eq_klBasis_repr_of_forall_length_le h₀ X
  have h1 : DegLE (hb.klBasis.repr X w₀) (L w₀ : ℤ) := by
    rw [← htop]
    exact hXdeg w₀
  have hdeg : hb.DegCoeff (X - hb.klBasis.repr X w₀ • hb.kl w₀) ((L w₀ : ℤ) - 1) := by
    intro u
    rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hu : u = w₀
    · rw [hu, hb.repr_kl_self, mul_one, htop, sub_self]
      exact degLE_zero _
    · have hLu := L.lt_of_forall_length_le cs h₀ hu
      refine ((hXdeg u).mono (by omega)).sub ?_
      exact (h1.mul (isNegative_iff_degLE.mp (hb.isNegative_repr_kl hu))).mono (by omega)
  have h := hb.degLE_klBasis_repr hdeg z
  rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, hb.klBasis_repr_kl,
    Finsupp.single_apply, ite_eq_right (Ne.symm hz), smul_zero, sub_zero, hX] at h
  exact h

end HeckeBasis

namespace KLData

variable {hb : HeckeBasis cs L H} (D : KLData hb)

/-- **Lusztig, Proposition 13.8.** If `W` is finite with longest element `w₀`, then
`a(w₀) = L(w₀)` and `a(w) < L(w₀)` for `w ≠ w₀`. -/
theorem a_longest {w₀ : W} (h₀ : ∀ w : W, cs.length w ≤ cs.length w₀) :
    D.a w₀ = L w₀ ∧ ∀ w : W, w ≠ w₀ → D.a w < L w₀ := by
  have hlt : ∀ w : W, w ≠ w₀ → D.a w < L w₀ := by
    intro w hw
    obtain ⟨x, y, hxy⟩ := D.a_attained w
    rw [D.h_apply] at hxy
    by_contra hge
    exact hxy (hb.degLE_klStructConst_of_ne_longest h₀ x y hw _ (by omega))
  refine ⟨le_antisymm ?_ ?_, hlt⟩
  · -- `a(w₀) ≤ L(w₀)`: `h_{x,y,w₀}` is the coefficient of `T_{w₀}` in `c_x c_y`
    obtain ⟨x, y, hxy⟩ := D.a_attained w₀
    rw [D.h_apply] at hxy
    by_contra hgt
    have h1 : DegLE (hb.klStructConst x y w₀) (L w₀ : ℤ) := by
      unfold HeckeBasis.klStructConst
      rw [← hb.repr_eq_klBasis_repr_of_forall_length_le h₀]
      exact hb.degLE_repr_mul_weight (hb.degCoeff_kl x) (hb.degCoeff_kl y) w₀
    exact hxy (h1 _ (by omega))
  · -- `L(w₀) ≤ a(w₀)`: otherwise `L(w₀) - 1` is a bound
    by_contra hlt'
    rw [not_le] at hlt'
    have hall : ∀ x y z, DegLE (hb.klStructConst x y z) ((L w₀ - 1 : ℕ) : ℤ) := by
      intro x y z k hk
      by_contra hne
      rw [← D.h_apply] at hne
      have h1 := D.a_bound x y z k hne
      by_cases hz : z = w₀
      · rw [hz] at h1
        omega
      · have h2 := hlt z hz
        omega
    have hbound := hb.isBound_of_degLE_klStructConst hall
    have htop : parabolic cs (Set.univ : Set B) = ⊤ := by
      unfold parabolic
      rw [Set.image_univ, cs.subgroup_closure_range_simple]
    have hlong : IsLongest cs Set.univ w₀ :=
      ⟨by rw [htop]; exact Subgroup.mem_top w₀, fun u _ => h₀ u⟩
    have h2 := hb.le_of_isBound_of_isLongest hlong hbound
    omega

end KLData

end LusztigBound
