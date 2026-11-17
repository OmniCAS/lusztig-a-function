/-
Longest elements of finite standard parabolic subgroups, and the coefficients `f_{b,w_I,w_I}`
and `f_{w_I,w_I,b}` (Lemma 6.1 of Q. Tang, *Lusztig's sharp bound for Hecke algebras*,
hexagon:2611.00210).
-/
import LusztigBound.Sharp.Trace

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Weights of inverses, words in `I` -/

/-- `L(x⁻¹) = L(x)`. -/
theorem WeightFunction.map_inv_aux (L : WeightFunction cs) : ∀ (n : ℕ) (x : W),
    cs.length x = n → L x⁻¹ = L x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx
  by_cases h1 : x = 1
  · subst h1
    rw [inv_one]
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
  have hlen := cs.isRightDescent_iff.mp hi
  have hlt : cs.length (x * cs.simple i) < n := hx ▸ hi
  have e1 : x * cs.simple i * cs.simple i = x := by
    rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
  have e2 : cs.simple i * (x * cs.simple i)⁻¹ = x⁻¹ := by
    rw [mul_inv_rev, cs.inv_simple, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have a1 := L.map_mul_of_length_add (x * cs.simple i) (cs.simple i)
    (by rw [e1, cs.length_simple]; omega)
  have a2 := L.map_mul_of_length_add (cs.simple i) (x * cs.simple i)⁻¹
    (by rw [e2, cs.length_inv, cs.length_inv, cs.length_simple]; omega)
  rw [e1] at a1
  rw [e2] at a2
  have a3 : L.toFun (x * cs.simple i)⁻¹ = L.toFun (x * cs.simple i) :=
    ih _ hlt (x * cs.simple i) rfl
  show L.toFun x⁻¹ = L.toFun x
  omega

/-- `L(x⁻¹) = L(x)`. -/
theorem WeightFunction.map_inv (L : WeightFunction cs) (x : W) : L x⁻¹ = L x :=
  L.map_inv_aux cs _ x rfl

/-- A word in the letters of `I` represents an element of `W_I`. -/
theorem wordProd_mem_parabolic {I : Set B} : ∀ ω : List B, (∀ s ∈ ω, s ∈ I) →
    cs.wordProd ω ∈ parabolic cs I
  | [], _ => by
    rw [cs.wordProd_nil]
    exact Subgroup.one_mem _
  | a :: ω, h => by
    rw [cs.wordProd_cons]
    exact Subgroup.mul_mem _ (simple_mem_parabolic cs (h a (by simp)))
      (wordProd_mem_parabolic ω fun s hs => h s (by simp [hs]))

theorem mem_of_mem_deleteFrom {I : Finset ℕ} : ∀ (ω : List B) (k : ℕ) (s : B),
    s ∈ deleteFrom I k ω → s ∈ ω
  | [], k, s, h => by
    rw [deleteFrom_nil] at h
    exact h
  | a :: ω, k, s, h => by
    by_cases hk : k ∈ I
    · rw [deleteFrom_cons_of_mem hk] at h
      exact List.mem_cons_of_mem _ (mem_of_mem_deleteFrom ω (k + 1) s h)
    · rw [deleteFrom_cons_of_notMem hk] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_deleteFrom ω (k + 1) s h')

/-! ### Roots of `W_I` and longest elements -/

/-- A root of `W_I` has no coordinates outside `I`. -/
theorem apply_eq_zero_of_mem_parabolicRoots {I : Set B} {γ : B →₀ ℝ}
    (hγ : γ ∈ parabolicRoots cs I) {j : B} (hj : j ∉ I) : γ j = 0 := by
  obtain ⟨u, hu, i, hi, rfl⟩ := hγ
  rw [rho_apply_of_mem_parabolic cs hu hj]
  exact simpleRoot_apply_of_ne fun h => hj (h ▸ hi)

theorem rho_mem_parabolicRoots {I : Set B} {u : W} (hu : u ∈ parabolic cs I) {γ : B →₀ ℝ}
    (hγ : γ ∈ parabolicRoots cs I) : rho cs u γ ∈ parabolicRoots cs I := by
  obtain ⟨u', hu', i, hi, rfl⟩ := hγ
  exact ⟨u * u', (parabolic cs I).mul_mem hu hu', i, hi, by rw [rho_mul]⟩

theorem neg_mem_parabolicRoots {I : Set B} {γ : B →₀ ℝ} (hγ : γ ∈ parabolicRoots cs I) :
    -γ ∈ parabolicRoots cs I := by
  obtain ⟨u, hu, i, hi, rfl⟩ := hγ
  exact ⟨u * cs.simple i, (parabolic cs I).mul_mem hu (simple_mem_parabolic cs hi), i, hi,
    by rw [rho_mul, rho_simple_simpleRoot, map_neg]⟩

/-- If every `s ∈ I` is a right descent of `x`, then `x` inverts every positive root of
`W_I`. -/
theorem isInversion_of_forall_isRightDescent {I : Set B} {x : W}
    (hd : ∀ i ∈ I, cs.IsRightDescent x i) {γ : B →₀ ℝ} (hγ : γ ∈ parabolicRoots cs I)
    (hpos : IsPosRoot cs γ) : IsInversion cs x γ := by
  refine ⟨hpos, fun k => ?_⟩
  have h := dual_apply_eq_sum (-((Finsupp.lapply k : (B →₀ ℝ) →ₗ[ℝ] ℝ).comp (rho cs x))) γ
  have hnn : 0 ≤ (-((Finsupp.lapply k : (B →₀ ℝ) →ₗ[ℝ] ℝ).comp (rho cs x))) γ := by
    rw [h, Finsupp.sum]
    refine Finset.sum_nonneg fun j hj => mul_nonneg (hpos.nonneg j) ?_
    have hjI : j ∈ I := by
      by_contra hjI
      exact (Finsupp.mem_support_iff.mp hj) (apply_eq_zero_of_mem_parabolicRoots cs hγ hjI)
    show 0 ≤ -(rho cs x (simpleRoot j) k)
    exact neg_nonneg.mpr (nonpos_rho_simpleRoot cs (hd j hjI) k)
  have hnn' : 0 ≤ -(rho cs x γ k) := hnn
  linarith

/-- An element of `W_I` which has every `s ∈ I` as a right descent is a longest element of
`W_I`. -/
theorem isLongest_of_forall_isRightDescent {I : Set B} {x : W} (hx : x ∈ parabolic cs I)
    (hd : ∀ i ∈ I, cs.IsRightDescent x i) : IsLongest cs I x := by
  refine ⟨hx, fun u hu => ?_⟩
  have hsub : {γ : B →₀ ℝ | IsInversion cs u γ} ⊆ {γ : B →₀ ℝ | IsInversion cs x γ} :=
    fun γ hγ => isInversion_of_forall_isRightDescent cs hd
      (mem_parabolicRoots_of_isInversion cs hu hγ) hγ.isPosRoot
  have h := Set.ncard_le_ncard hsub (finite_setOf_isInversion cs x)
  rwa [ncard_setOf_isInversion cs _ u rfl, ncard_setOf_isInversion cs _ x rfl] at h

variable {cs}

/-- A longest element of `W_I` inverts every positive root of `W_I`. -/
theorem IsLongest.isInversion {I : Set B} {w : W} (hw : IsLongest cs I w) {γ : B →₀ ℝ}
    (hγ : γ ∈ parabolicRoots cs I) (hpos : IsPosRoot cs γ) : IsInversion cs w γ :=
  isInversion_of_forall_isRightDescent cs (fun _ hi => hw.isRightDescent hi) hγ hpos

theorem IsLongest.inv {I : Set B} {w : W} (hw : IsLongest cs I w) : IsLongest cs I w⁻¹ :=
  ⟨(parabolic cs I).inv_mem hw.1, fun u hu => by
    rw [cs.length_inv]
    exact hw.2 u hu⟩

/-- The longest element of `W_I` is unique. -/
theorem IsLongest.eq {I : Set B} {x w : W} (hx : IsLongest cs I x) (hw : IsLongest cs I w) :
    x = w := by
  have hz : w⁻¹ * x ∈ parabolic cs I :=
    (parabolic cs I).mul_mem ((parabolic cs I).inv_mem hw.1) hx.1
  have hempty : {γ : B →₀ ℝ | IsInversion cs (w⁻¹ * x) γ} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun γ hγ => ?_
    have hγI := mem_parabolicRoots_of_isInversion cs hz hγ
    have h1 := (hx.isInversion hγI hγ.isPosRoot).nonpos
    have hroot : IsRoot cs (rho cs x γ) := hγ.isPosRoot.isRoot.map_rho x
    have hneg : IsPosRoot cs (-(rho cs x γ)) := ⟨hroot.neg, h1.neg⟩
    have hnegI : -(rho cs x γ) ∈ parabolicRoots cs I :=
      neg_mem_parabolicRoots cs (rho_mem_parabolicRoots cs hx.1 hγI)
    have h2 := (hw.inv.isInversion hnegI hneg).nonpos
    rw [map_neg] at h2
    have h3 : Nonpos (rho cs w⁻¹ (rho cs x γ)) := by
      have h := hγ.nonpos
      rwa [rho_mul] at h
    exact (hroot.map_rho w⁻¹).ne_zero (eq_zero_of_nonneg_of_nonpos (nonpos_neg_iff.mp h2) h3)
  have hlen : cs.length (w⁻¹ * x) = 0 := by
    rw [← ncard_setOf_isInversion cs _ (w⁻¹ * x) rfl, hempty, Set.ncard_empty]
  have h1 := cs.length_eq_zero_iff.mp hlen
  calc x = w * (w⁻¹ * x) := by group
    _ = w := by rw [h1, mul_one]

/-- The longest element of `W_I` is an involution. -/
theorem IsLongest.inv_eq {I : Set B} {w : W} (hw : IsLongest cs I w) : w⁻¹ = w :=
  hw.inv.eq hw

/-! ### Structure constants -/

namespace HeckeBasis

variable {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  (hb : HeckeBasis cs L H)

/-- If `k ∈ W_I` and `T_z` occurs in `T_x T_k`, then `z ∈ x W_I`. -/
theorem inv_mul_mem_of_structConst_ne_zero {I : Set B} {x k z : W} (hk : k ∈ parabolic cs I)
    (h : hb.structConst x k z ≠ 0) : x⁻¹ * z ∈ parabolic cs I := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced k
  rw [HeckeBasis.structConst, hb.repr_basis_mul_basis_wordProd x z ω hω] at h
  obtain ⟨J, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hz : x * cs.wordProd (deleteFrom J 0 ω) = z := by
    by_contra hcon
    rw [ite_eq_right hcon] at hne
    exact hne rfl
  rw [← hz, inv_mul_cancel_left]
  exact wordProd_mem_parabolic cs _ fun s hs =>
    mem_of_mem_reduced_word cs ω hω hk s (mem_of_mem_deleteFrom ω 0 s hs)

/-- `f_{w,b,w}` is monic of degree `L(b)`, for a longest element `w` of `W_I` and `b ∈ W_I`:
in the expansion (1.2) of `T_w T_b` along a reduced word of `b`, the term in which every letter
is deleted is `ξ_I T_w` with `ξ_I` monic of degree `L(b)`, and every other term has smaller
degree. -/
theorem monicDeg_structConst_longest_mid {I : Set B} {w b : W} (hw : IsLongest cs I w)
    (hbI : b ∈ parabolic cs I) : MonicDeg (hb.structConst w b w) (L b) := by
  classical
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced b
    have hletters := mem_of_mem_reduced_word cs ω hω hbI
    have hdel : ∀ i, deleteFrom (Finset.range ω.length) 0 (ω.take i) = [] := fun i =>
      deleteFrom_eq_nil _ 0 fun j _ hj => Finset.mem_range.mpr (by
        have := List.length_take_le' i ω
        omega)
    have hdel' : IsDeletionSequence cs w ω (Finset.range ω.length) := by
      intro i hi
      have hi' : i < ω.length := Finset.mem_range.mp hi
      refine ⟨hi', ?_⟩
      rw [hdel i, cs.wordProd_nil, mul_one]
      exact hw.isRightDescent (hletters _ (List.getElem_mem hi'))
    have hz : w * cs.wordProd (deleteFrom (Finset.range ω.length) 0 ω) = w := by
      have h := hdel ω.length
      rw [List.take_length] at h
      rw [h, cs.wordProd_nil, mul_one]
    rw [HeckeBasis.structConst, hb.repr_basis_mul_basis_wordProd _ _ ω hω,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single (Finset.range ω.length)]
    · rw [ite_eq_left hz, ← L.posWeight_range ω hω]
      exact (L.coeff_xiProd ω _).1
    · intro J hJ hne
      have hJdel := mem_deletionSequences.mp hJ
      have hsub : J ⊆ Finset.range ω.length := fun i hi =>
        Finset.mem_range.mpr (hJdel.lt_length hi)
      split_ifs
      · refine (L.coeff_xiProd ω J).2 _ ?_
        rw [← L.posWeight_range ω hω]
        exact_mod_cast L.posWeight_lt ω hsub hne
      · simp
    · intro h
      exact absurd (mem_deletionSequences.mpr hdel') h
  · by_contra hne
    have := hb.le_weight_of_coeff_ne_zero hne
    omega

/-- **Lemma 6.1.** `f_{w_I,w_I,b}` is monic of degree `L(b)` for `b ∈ W_I`. -/
theorem monicDeg_structConst_longest_right {I : Set B} {w b : W} (hw : IsLongest cs I w)
    (hbI : b ∈ parabolic cs I) : MonicDeg (hb.structConst w w b) (L b) := by
  rw [hb.structConst_symm' w w b, hw.inv_eq]
  exact hb.monicDeg_structConst_longest_mid hw hbI

/-- **Lemma 6.1.** `f_{b,w_I,w_I}` is monic of degree `L(b)` for `b ∈ W_I`. -/
theorem monicDeg_structConst_longest_left {I : Set B} {w b : W} (hw : IsLongest cs I w)
    (hbI : b ∈ parabolic cs I) : MonicDeg (hb.structConst b w w) (L b) := by
  rw [hb.structConst_cyclic b w w, hw.inv_eq]
  have h := hb.monicDeg_structConst_longest_right hw ((parabolic cs I).inv_mem hbI)
  rwa [L.map_inv cs b] at h

end HeckeBasis

end LusztigBound
