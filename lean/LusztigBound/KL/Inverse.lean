/-
The antiautomorphism `♭ : T_w ↦ T_{w⁻¹}` of the Hecke algebra and the symmetry of the
Kazhdan–Lusztig basis under inversion (G. Lusztig, *Hecke algebras with unequal parameters*,
3.4, 5.6, 8.1, 13.1(e), 13.9, 14.1).

* `HeckeBasis.flat`: the linear map `T_w ↦ T_{w⁻¹}`. It reverses products (`flat_mul`), commutes
  with the bar involution (`flat_bar`) and maps `c_w` to `c_{w⁻¹}` (`flat_kl`).
* `klStructConst_inv`: `h_{x,y,z} = h_{y⁻¹,x⁻¹,z⁻¹}`. `aFun_inv`: `a(z⁻¹) = a(z)`.
* For a Kazhdan–Lusztig datum `D`: `KLData.h_inv`, `a_inv`, `gamma_inv`, `p_inv`,
  `IsLeading.inv`, `leL_inv` (`w ≤_L w'` iff `w⁻¹ ≤_R w'⁻¹`), `leLR_inv`.

That `♭` reverses products is read off from the symmetries of the structure constants
`f_{x,y,z}` (`structConst_cyclic`, `structConst_symm'` in `Sharp/Trace.lean`).
-/
import LusztigBound.KL.Cells

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-! ### The antiautomorphism `♭` -/

/-- The linear map `♭ : H → H` with `T_w ↦ T_{w⁻¹}` (Lusztig 3.4). -/
noncomputable def flat : H →ₗ[ℤ[T;T⁻¹]] H :=
  hb.basis.constr ℤ[T;T⁻¹] fun w => hb.basis w⁻¹

theorem flat_basis (w : W) : hb.flat (hb.basis w) = hb.basis w⁻¹ :=
  hb.basis.constr_basis _ _ w

/-- The coefficient of `T_w` in `X^♭` is the coefficient of `T_{w⁻¹}` in `X`. -/
theorem repr_flat (X : H) (w : W) : hb.basis.repr (hb.flat X) w = hb.basis.repr X w⁻¹ := by
  classical
  refine hb.basis_induction
    (p := fun X => hb.basis.repr (hb.flat X) w = hb.basis.repr X w⁻¹) ?_ ?_ ?_ ?_ X
  · intro z
    rw [hb.flat_basis, hb.basis.repr_self, hb.basis.repr_self, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : z⁻¹ = w
    · rw [ite_eq_left h, ite_eq_left (by rw [← h, inv_inv])]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', inv_inv]))]
  · simp
  · intro x y hx hy
    simp only [map_add, Finsupp.add_apply, hx, hy]
  · intro a x hx
    simp only [map_smul, Finsupp.smul_apply, hx]

theorem flat_one : hb.flat 1 = 1 := by
  rw [← hb.basis_one, hb.flat_basis, inv_one]

/-- `♭` is an involution. -/
theorem flat_flat (X : H) : hb.flat (hb.flat X) = X :=
  hb.basis.repr.injective (Finsupp.ext fun w => by rw [hb.repr_flat, hb.repr_flat, inv_inv])

/-- `(T_x T_y)^♭ = T_{y⁻¹} T_{x⁻¹}`: this is `f_{x,y,w⁻¹} = f_{y⁻¹,x⁻¹,w}`. -/
theorem flat_basis_mul_basis (x y : W) :
    hb.flat (hb.basis x * hb.basis y) = hb.basis y⁻¹ * hb.basis x⁻¹ := by
  refine hb.basis.repr.injective (Finsupp.ext fun w => ?_)
  rw [hb.repr_flat]
  have h1 := hb.structConst_cyclic x y w⁻¹
  have h2 := hb.structConst_symm' y w x⁻¹
  unfold HeckeBasis.structConst at h1 h2
  rw [inv_inv] at h1
  rw [h1, h2]

/-- `♭` reverses products: `(XY)^♭ = Y^♭ X^♭`. -/
theorem flat_mul (X Y : H) : hb.flat (X * Y) = hb.flat Y * hb.flat X := by
  refine hb.basis_induction (p := fun X => hb.flat (X * Y) = hb.flat Y * hb.flat X)
    ?_ ?_ ?_ ?_ X
  · intro x
    refine hb.basis_induction
      (p := fun Y => hb.flat (hb.basis x * Y) = hb.flat Y * hb.flat (hb.basis x)) ?_ ?_ ?_ ?_ Y
    · intro y
      rw [hb.flat_basis_mul_basis, hb.flat_basis, hb.flat_basis]
    · simp
    · intro a b ha hb'
      rw [mul_add, map_add, map_add, add_mul, ha, hb']
    · intro a b hb'
      rw [mul_smul_comm, map_smul, map_smul, smul_mul_assoc, hb']
  · simp
  · intro a b ha hb'
    rw [add_mul, map_add, map_add, mul_add, ha, hb']
  · intro a b hb'
    rw [smul_mul_assoc, map_smul, map_smul, mul_smul_comm, hb']

/-- `♭` maps `T_w⁻¹` to `T_{w⁻¹}⁻¹`. -/
theorem flat_binv (w : W) : hb.flat (hb.binv w) = hb.binv w⁻¹ := by
  refine hb.eq_binv_of_mul_eq_one ?_
  rw [← hb.flat_basis, ← hb.flat_mul, hb.mul_binv, hb.flat_one]

/-- `♭` commutes with the bar involution. -/
theorem flat_bar (X : H) : hb.flat (hb.bar X) = hb.bar (hb.flat X) := by
  refine hb.basis_induction (p := fun X => hb.flat (hb.bar X) = hb.bar (hb.flat X)) ?_ ?_ ?_ ?_ X
  · intro w
    rw [hb.bar_basis, hb.flat_binv, hb.flat_basis, hb.bar_basis]
  · simp
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  · intro a x hx
    rw [hb.bar_smul, map_smul, map_smul, hb.bar_smul, hx]

/-! ### The Kazhdan–Lusztig basis -/

/-- **Lusztig 5.6.** `c_w^♭ = c_{w⁻¹}`. -/
theorem flat_kl (w : W) : hb.flat (hb.kl w) = hb.kl w⁻¹ := by
  have hδ := hb.eq_zero_of_bar_eq_of_isNegative (δ := hb.flat (hb.kl w) - hb.kl w⁻¹)
    (by rw [map_sub, ← hb.flat_bar, hb.bar_kl, hb.bar_kl]) (fun z => by
      have e : hb.flat (hb.kl w) - hb.kl w⁻¹ =
          hb.flat (hb.kl w - hb.basis w) - (hb.kl w⁻¹ - hb.basis w⁻¹) := by
        rw [map_sub, hb.flat_basis]
        abel
      rw [e, map_sub, Finsupp.sub_apply, hb.repr_flat]
      exact (hb.isNegative_repr_kl_sub w z⁻¹).sub (hb.isNegative_repr_kl_sub w⁻¹ z))
  exact sub_eq_zero.mp hδ

/-- **Lusztig 5.6(a).** `p_{y⁻¹,w⁻¹} = p_{y,w}`. -/
theorem repr_kl_inv (w y : W) : hb.basis.repr (hb.kl w⁻¹) y⁻¹ = hb.basis.repr (hb.kl w) y := by
  rw [← hb.flat_kl, hb.repr_flat, inv_inv]

theorem klBasis_repr_kl (w : W) : hb.klBasis.repr (hb.kl w) = Finsupp.single w 1 := by
  rw [← hb.klBasis_apply, hb.klBasis.repr_self]

/-- The coordinate of `X^♭` at `c_z` is the coordinate of `X` at `c_{z⁻¹}`. -/
theorem klBasis_repr_flat (X : H) (z : W) :
    hb.klBasis.repr (hb.flat X) z = hb.klBasis.repr X z⁻¹ := by
  classical
  have key : (hb.klBasis.coord z).comp hb.flat = hb.klBasis.coord z⁻¹ := by
    refine hb.klBasis.ext fun w => ?_
    rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.coord_apply,
      hb.klBasis_apply, hb.flat_kl, hb.klBasis_repr_kl, hb.klBasis_repr_kl,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : w⁻¹ = z
    · rw [ite_eq_left h, ite_eq_left (by rw [← h, inv_inv])]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', inv_inv]))]
  have h := LinearMap.congr_fun key X
  simpa only [LinearMap.comp_apply, Module.Basis.coord_apply] using h

/-- **Lusztig 13.1(e).** `h_{x,y,z} = h_{y⁻¹,x⁻¹,z⁻¹}`. -/
theorem klStructConst_inv (x y z : W) :
    hb.klStructConst x y z = hb.klStructConst y⁻¹ x⁻¹ z⁻¹ := by
  unfold klStructConst
  rw [← hb.flat_kl, ← hb.flat_kl, ← hb.flat_mul, hb.klBasis_repr_flat, inv_inv]

theorem aSet_inv (z : W) : hb.aSet z⁻¹ = hb.aSet z := by
  ext n
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨y⁻¹, x⁻¹, ?_⟩
    rwa [hb.klStructConst_inv, inv_inv] at h
  · rintro ⟨x, y, h⟩
    refine ⟨y⁻¹, x⁻¹, ?_⟩
    rwa [← hb.klStructConst_inv]

/-- **Lusztig, Proposition 13.9(a).** `a(z⁻¹) = a(z)`. -/
theorem aFun_inv (z : W) : hb.aFun z⁻¹ = hb.aFun z := by
  unfold aFun
  rw [hb.aSet_inv]

end HeckeBasis

namespace KLData

variable {hb : HeckeBasis cs L H} (D : KLData hb)

/-! ### The datum under inversion -/

/-- **Lusztig 13.1(e).** `h_{x,y,z} = h_{y⁻¹,x⁻¹,z⁻¹}`. -/
theorem h_inv (x y z : W) : D.h x y z = D.h y⁻¹ x⁻¹ z⁻¹ := by
  rw [D.h_apply, D.h_apply, hb.klStructConst_inv]

/-- **Lusztig, Proposition 13.9(a).** `a(z⁻¹) = a(z)`. -/
theorem a_inv (z : W) : D.a z⁻¹ = D.a z := by
  rw [D.a_eq]
  exact hb.aFun_inv z

/-- **Lusztig, Proposition 13.9(b).** `γ_{x,y,z} = γ_{y⁻¹,x⁻¹,z⁻¹}`. -/
theorem gamma_inv (x y z : W) : D.gamma x y z = D.gamma y⁻¹ x⁻¹ z⁻¹ := by
  unfold KLData.gamma
  rw [D.h_inv x y z⁻¹, inv_inv, D.a_inv]

/-- **Lusztig 5.6(a).** `p_{y⁻¹,w⁻¹} = p_{y,w}`. -/
theorem p_inv (y w : W) : D.p y⁻¹ w⁻¹ = D.p y w := by
  unfold KLData.p HeckeBasis.stdCoeff
  rw [D.c_eq]
  exact hb.repr_kl_inv w y

theorem p_one_inv (z : W) : D.p 1 z⁻¹ = D.p 1 z := by
  have h := D.p_inv 1 z
  rwa [inv_one] at h

/-- **Lusztig 14.1.** `Δ(z⁻¹) = Δ(z)` and `n_{z⁻¹} = n_z`. -/
theorem IsLeading.inv {D : KLData hb} {z : W} {d : ℕ} {n : ℤ} (h : D.IsLeading z d n) :
    D.IsLeading z⁻¹ d n := by
  unfold KLData.IsLeading at h ⊢
  rw [D.p_one_inv]
  exact h

/-- **Lusztig 14.1.** `z ∈ 𝒟` implies `z⁻¹ ∈ 𝒟`. -/
theorem inv_mem_distinguished {z : W} (h : z ∈ D.distinguished) : z⁻¹ ∈ D.distinguished := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [D.a_inv]
  exact hn.inv

/-! ### The preorders under inversion (Lusztig 8.1) -/

theorem arrowL_inv {w w' : W} : D.arrowL w⁻¹ w'⁻¹ ↔ D.arrowR w w' := by
  unfold KLData.arrowL KLData.arrowR
  refine exists_congr fun i => ?_
  rw [D.h_inv (cs.simple i) w'⁻¹ w⁻¹, inv_inv, inv_inv, cs.inv_simple]

theorem arrowR_inv {w w' : W} : D.arrowR w⁻¹ w'⁻¹ ↔ D.arrowL w w' := by
  have h := D.arrowL_inv (w := w⁻¹) (w' := w'⁻¹)
  rw [inv_inv, inv_inv] at h
  exact h.symm

theorem leR_inv_of_leL {w w' : W} (h : D.leL w w') : D.leR w⁻¹ w'⁻¹ := by
  unfold KLData.leL at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (D.arrowR_inv.mpr hbc)

theorem leL_inv_of_leR {w w' : W} (h : D.leR w w') : D.leL w⁻¹ w'⁻¹ := by
  unfold KLData.leR at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (D.arrowL_inv.mpr hbc)

/-- **Lusztig 8.1.** `w ≤_L w'` if and only if `w⁻¹ ≤_R w'⁻¹`. -/
theorem leL_inv (w w' : W) : D.leL w w' ↔ D.leR w⁻¹ w'⁻¹ :=
  ⟨D.leR_inv_of_leL, fun h => by
    have h' := D.leL_inv_of_leR h
    rwa [inv_inv, inv_inv] at h'⟩

/-- `w ≤_R w'` if and only if `w⁻¹ ≤_L w'⁻¹`. -/
theorem leR_inv (w w' : W) : D.leR w w' ↔ D.leL w⁻¹ w'⁻¹ :=
  ⟨D.leL_inv_of_leR, fun h => by
    have h' := D.leR_inv_of_leL h
    rwa [inv_inv, inv_inv] at h'⟩

theorem leLR_inv_of_leLR {w w' : W} (h : D.leLR w w') : D.leLR w⁻¹ w'⁻¹ := by
  unfold KLData.leLR at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases hbc with hL | hR
    · exact Or.inr (D.arrowR_inv.mpr hL)
    · exact Or.inl (D.arrowL_inv.mpr hR)

/-- **Lusztig 8.1.** `w ≤_LR w'` if and only if `w⁻¹ ≤_LR w'⁻¹`. -/
theorem leLR_inv (w w' : W) : D.leLR w w' ↔ D.leLR w⁻¹ w'⁻¹ :=
  ⟨D.leLR_inv_of_leLR, fun h => by
    have h' := D.leLR_inv_of_leLR h
    rwa [inv_inv, inv_inv] at h'⟩

theorem eqvR_inv_of_eqvL {w w' : W} (h : D.eqvL w w') : D.eqvR w⁻¹ w'⁻¹ :=
  ⟨D.leR_inv_of_leL h.1, D.leR_inv_of_leL h.2⟩

theorem eqvL_inv_of_eqvR {w w' : W} (h : D.eqvR w w') : D.eqvL w⁻¹ w'⁻¹ :=
  ⟨D.leL_inv_of_leR h.1, D.leL_inv_of_leR h.2⟩

end KLData

end LusztigBound
