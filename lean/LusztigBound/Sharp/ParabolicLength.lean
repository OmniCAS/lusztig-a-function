/-
Standard parabolic subgroups: minimal coset representatives, lengths with the longest element,
opposition (classical; Humphreys §1.10, Björner–Brenti §2.4; used in §5 of Q. Tang, *Lusztig's
sharp bound for Hecke algebras*, hexagon:2611.00210).

* If every `s ∈ I` is a right descent of `x`, then `W_I` is finite, and for its longest element
  `w_I` the element `x w_I` has no right descent in `I`.
* An element `q` without right descents in `I` maps the positive roots of `W_I` to positive
  roots, and `ℓ(q k) = ℓ(q) + ℓ(k)` for `k ∈ W_I`.
* `ℓ(w_I k) = ℓ(k w_I) = ℓ(w_I) - ℓ(k)` for `k ∈ W_I`.
* Opposition: `w_I α_i = -α_j` with `j ∈ I`, for `i ∈ I`.
* If `q` has no right descent in `I` and maps a positive root `δ` of `W_I` to a simple root, then
  `δ` is a simple root.
-/
import LusztigBound.Sharp.Cone

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Roots of `W_I` -/

theorem parabolicRoots_mono {I J : Set B} (h : I ⊆ J) :
    parabolicRoots cs I ⊆ parabolicRoots cs J := by
  rintro γ ⟨u, hu, i, hi, rfl⟩
  exact ⟨u, parabolic_mono cs h hu, i, h hi, rfl⟩

theorem simpleRoot_mem_parabolicRoots {I : Set B} {i : B} (hi : i ∈ I) :
    simpleRoot i ∈ parabolicRoots cs I :=
  ⟨1, Subgroup.one_mem _, i, hi, by rw [rho_one]⟩

/-! ### Descents and finiteness -/

/-- If every `s ∈ I` is a right descent of `x`, then the elements of `W_I` have length at most
`ℓ(x)`: their inversions are inversions of `x`. -/
theorem length_le_of_forall_isRightDescent {I : Set B} {x : W}
    (hd : ∀ i ∈ I, cs.IsRightDescent x i) {k : W} (hk : k ∈ parabolic cs I) :
    cs.length k ≤ cs.length x := by
  have hsub : {γ : B →₀ ℝ | IsInversion cs k γ} ⊆ {γ : B →₀ ℝ | IsInversion cs x γ} :=
    fun γ hγ => isInversion_of_forall_isRightDescent cs hd
      (mem_parabolicRoots_of_isInversion cs hk hγ) hγ.isPosRoot
  have h := Set.ncard_le_ncard hsub (finite_setOf_isInversion cs x)
  rwa [ncard_setOf_isInversion cs _ k rfl, ncard_setOf_isInversion cs _ x rfl] at h

/-- If every `s ∈ I` is a right descent of `x`, then `W_I` is finite (for `S` finite). In
particular the right descent set of an element is spherical. -/
theorem finite_parabolic_of_forall_isRightDescent [Finite B] {I : Set B} {x : W}
    (hd : ∀ i ∈ I, cs.IsRightDescent x i) : (parabolic cs I : Set W).Finite :=
  (finite_setOf_length_le cs (cs.length x)).subset fun _ hk =>
    length_le_of_forall_isRightDescent cs hd hk

/-! ### Minimal coset representatives -/

/-- If no `s ∈ I` is a right descent of `q`, then `q` maps the positive roots of `W_I` to
positive roots. -/
theorem nonneg_rho_of_forall_not_isRightDescent {I : Set B} {q : W}
    (hq : ∀ i ∈ I, ¬cs.IsRightDescent q i) {γ : B →₀ ℝ} (hγ : γ ∈ parabolicRoots cs I)
    (hpos : IsPosRoot cs γ) : Nonneg (rho cs q γ) := by
  intro k
  have h := dual_apply_eq_sum ((Finsupp.lapply k : (B →₀ ℝ) →ₗ[ℝ] ℝ).comp (rho cs q)) γ
  have hnn : 0 ≤ ((Finsupp.lapply k : (B →₀ ℝ) →ₗ[ℝ] ℝ).comp (rho cs q)) γ := by
    rw [h, Finsupp.sum]
    refine Finset.sum_nonneg fun j hj => mul_nonneg (hpos.nonneg j) ?_
    have hjI : j ∈ I := by
      by_contra hjI
      exact (Finsupp.mem_support_iff.mp hj) (apply_eq_zero_of_mem_parabolicRoots cs hγ hjI)
    show 0 ≤ rho cs q (simpleRoot j) k
    exact nonneg_rho_simpleRoot cs (hq j hjI) k
  exact hnn

/-- If no `s ∈ I` is a right descent of `q`, then `ℓ(q k) = ℓ(q) + ℓ(k)` for all `k ∈ W_I`:
`q` is the minimal representative of the coset `q W_I`. -/
theorem length_mul_of_forall_not_isRightDescent {I : Set B} {q : W}
    (hq : ∀ i ∈ I, ¬cs.IsRightDescent q i) {k : W} (hk : k ∈ parabolic cs I) :
    cs.length (q * k) = cs.length q + cs.length k := by
  have hmem : k ∈ cone cs q := by
    rw [mem_cone_iff]
    intro γ hγq hγk
    have hγI := mem_parabolicRoots_of_isInversion cs ((parabolic cs I).inv_mem hk) hγk
    exact (hγq.isPosRoot.isRoot.map_rho q).not_nonpos_of_nonneg
      (nonneg_rho_of_forall_not_isRightDescent cs hq hγI hγq.isPosRoot) hγq.nonpos
  exact hmem

/-- If every `s ∈ I` is a right descent of `x` and `w_I` is the longest element of `W_I`, then
`x w_I` has no right descent in `I`. -/
theorem not_isRightDescent_mul_longest {I : Set B} {x wI : W}
    (hd : ∀ i ∈ I, cs.IsRightDescent x i) (hw : IsLongest cs I wI) {i : B} (hi : i ∈ I) :
    ¬cs.IsRightDescent (x * wI) i := by
  rw [not_isRightDescent_iff_nonneg, rho_mul]
  -- `-w_I α_i` is a positive root of `W_I`, inverted by `x`
  have h1 : Nonpos (rho cs wI (simpleRoot i)) := nonpos_rho_simpleRoot cs (hw.isRightDescent hi)
  have hroot : IsRoot cs (rho cs wI (simpleRoot i)) := (isRoot_simpleRoot cs i).map_rho wI
  have hpos : IsPosRoot cs (-(rho cs wI (simpleRoot i))) := ⟨hroot.neg, h1.neg⟩
  have hmem : -(rho cs wI (simpleRoot i)) ∈ parabolicRoots cs I :=
    neg_mem_parabolicRoots cs
      (rho_mem_parabolicRoots cs hw.1 (simpleRoot_mem_parabolicRoots cs hi))
  have h2 := (isInversion_of_forall_isRightDescent cs hd hmem hpos).nonpos
  rw [map_neg] at h2
  exact nonpos_neg_iff.mp h2

/-! ### Lengths with the longest element -/

variable {cs}

/-- The longest element of `W_I` is an involution: `w_I w_I = 1`. -/
theorem IsLongest.mul_self {I : Set B} {wI : W} (hw : IsLongest cs I wI) : wI * wI = 1 := by
  have h := inv_mul_cancel wI
  rwa [hw.inv_eq] at h

/-- `ℓ(w_I k) = ℓ(w_I) - ℓ(k)` for `k ∈ W_I`. -/
theorem IsLongest.length_mul {I : Set B} {wI k : W} (hw : IsLongest cs I wI)
    (hk : k ∈ parabolic cs I) : cs.length (wI * k) + cs.length k = cs.length wI := by
  have h := length_mul_add_two_mul cs wI k
  -- `N(w_I) ∩ Inv(k) = Inv(k)`
  have hset : {γ : B →₀ ℝ | IsInversion cs wI γ ∧ IsInversion cs k⁻¹ γ} =
      {γ : B →₀ ℝ | IsInversion cs k⁻¹ γ} := by
    ext γ
    constructor
    · exact fun h => h.2
    · intro hγ
      exact ⟨hw.isInversion
        (mem_parabolicRoots_of_isInversion cs ((parabolic cs I).inv_mem hk) hγ) hγ.isPosRoot, hγ⟩
  rw [hset, ncard_setOf_isInversion cs _ k⁻¹ rfl, cs.length_inv] at h
  omega

/-- `ℓ(k w_I) = ℓ(w_I) - ℓ(k)` for `k ∈ W_I`. -/
theorem IsLongest.length_mul' {I : Set B} {wI k : W} (hw : IsLongest cs I wI)
    (hk : k ∈ parabolic cs I) : cs.length (k * wI) + cs.length k = cs.length wI := by
  have h := hw.length_mul ((parabolic cs I).inv_mem hk)
  have e : (wI * k⁻¹)⁻¹ = k * wI := by rw [mul_inv_rev, inv_inv, hw.inv_eq]
  rw [← cs.length_inv (wI * k⁻¹), e, cs.length_inv] at h
  exact h

/-- **Opposition.** The longest element of `W_I` maps each simple root `α_i`, `i ∈ I`, to
`-α_j` for some `j ∈ I`: the element `w_I s_i w_I` has length `1`. -/
theorem IsLongest.exists_rho_simpleRoot {I : Set B} {wI : W} (hw : IsLongest cs I wI) {i : B}
    (hi : i ∈ I) : ∃ j ∈ I, rho cs wI (simpleRoot i) = -simpleRoot j := by
  have hsi : cs.simple i ∈ parabolic cs I := simple_mem_parabolic cs hi
  have hmem : wI * cs.simple i ∈ parabolic cs I := (parabolic cs I).mul_mem hw.1 hsi
  have h1 := hw.length_mul hsi
  have h2 := hw.length_mul' hmem
  rw [cs.length_simple] at h1
  have hlen : cs.length (wI * cs.simple i * wI) = 1 := by omega
  obtain ⟨j, hj⟩ := cs.length_eq_one_iff.mp hlen
  -- `j ∈ I`, since `s_j ∈ W_I` has the right descent `j`
  have hjI : j ∈ I := by
    by_contra hjI
    have hsj : cs.simple j ∈ parabolic cs I := hj ▸ (parabolic cs I).mul_mem hmem hw.1
    refine not_isRightDescent_of_mem_parabolic cs hsj hjI ?_
    show cs.length (cs.simple j * cs.simple j) < cs.length (cs.simple j)
    rw [cs.simple_mul_simple_self, cs.length_one, cs.length_simple]
    exact Nat.zero_lt_one
  -- the positive root `-w_I α_i` has the reflection `s_j`
  have hconj : rho cs (wI * cs.simple i * wI) = refl M (rho cs wI (simpleRoot i)) := by
    have h := rho_conj_simple cs wI i
    rwa [hw.inv_eq] at h
  have hneg : Nonpos (rho cs wI (simpleRoot i)) := nonpos_rho_simpleRoot cs (hw.isRightDescent hi)
  have hroot : IsRoot cs (rho cs wI (simpleRoot i)) := (isRoot_simpleRoot cs i).map_rho wI
  have hβ : IsPosRoot cs (-(rho cs wI (simpleRoot i))) := ⟨hroot.neg, hneg.neg⟩
  have hrefl : refl M (-(rho cs wI (simpleRoot i))) = refl M (simpleRoot j) := by
    rw [refl_neg, ← hconj, hj, rho_simple]
  have heq := eq_of_refl_eq cs hβ (isPosRoot_simpleRoot cs j) hrefl
  exact ⟨j, hjI, by rw [← heq, neg_neg]⟩

variable (cs)

/-! ### Simple roots under a minimal coset representative -/

/-- Let `q` have no right descent in `I`, and let `δ` be a positive root of `W_I` such that
`q δ` is a simple root. Then `δ` is a simple root `α_i`, `i ∈ I`.

Write `δ = ∑_{i ∈ I} c_i α_i` with `c_i ≥ 0`. The vectors `q α_i` are nonnegative, so each
`q α_i` with `c_i > 0` is a multiple of the simple root `q δ`, hence equal to it. -/
theorem eq_simpleRoot_of_rho_eq_simpleRoot {I : Set B} {q : W}
    (hq : ∀ i ∈ I, ¬cs.IsRightDescent q i) {δ : B →₀ ℝ} (hδI : δ ∈ parabolicRoots cs I)
    (hδ : IsPosRoot cs δ) {t : B} (h : rho cs q δ = simpleRoot t) :
    ∃ i ∈ I, δ = simpleRoot i := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hδ.isRoot.ne_zero
  have hsuppI : ∀ j ∈ δ.support, j ∈ I := by
    intro j hj
    by_contra hjI
    exact (Finsupp.mem_support_iff.mp hj) (apply_eq_zero_of_mem_parabolicRoots cs hδI hjI)
  have hi₀I : i₀ ∈ I := hsuppI i₀ hi₀
  have hci₀ : 0 < δ i₀ := lt_of_le_of_ne (hδ.nonneg i₀) (Ne.symm (Finsupp.mem_support_iff.mp hi₀))
  have hnn : Nonneg (rho cs q (simpleRoot i₀)) := nonneg_rho_simpleRoot cs (hq i₀ hi₀I)
  -- the coordinates of `q α_{i₀}` other than the `t`-th vanish
  have hzero : ∀ b, b ≠ t → rho cs q (simpleRoot i₀) b = 0 := by
    intro b hb
    have hsum := dual_apply_eq_sum ((Finsupp.lapply b : (B →₀ ℝ) →ₗ[ℝ] ℝ).comp (rho cs q)) δ
    have hl : ((Finsupp.lapply b : (B →₀ ℝ) →ₗ[ℝ] ℝ).comp (rho cs q)) δ = 0 := by
      show rho cs q δ b = 0
      rw [h]
      exact simpleRoot_apply_of_ne (Ne.symm hb)
    rw [hl, Finsupp.sum] at hsum
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
      mul_nonneg (hδ.nonneg j) (nonneg_rho_simpleRoot cs (hq j (hsuppI j hj)) b))).mp hsum.symm
      i₀ hi₀
    have hterm' : δ i₀ * rho cs q (simpleRoot i₀) b = 0 := hterm
    rcases mul_eq_zero.mp hterm' with h0 | h0
    · exact absurd h0 hci₀.ne'
    · exact h0
  -- so `q α_{i₀} = c α_t`, and `c = 1`
  have hform : rho cs q (simpleRoot i₀) = (rho cs q (simpleRoot i₀) t) • simpleRoot t := by
    refine Finsupp.ext fun b => ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases hb : b = t
    · rw [hb, simpleRoot_apply_self, mul_one]
    · rw [hzero b hb, simpleRoot_apply_of_ne (Ne.symm hb), mul_zero]
  have hroot : IsRoot cs (rho cs q (simpleRoot i₀)) := (isRoot_simpleRoot cs i₀).map_rho q
  have hnorm := hroot.bil_self
  rw [hform] at hnorm
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, bil_simpleRoot_self, mul_one] at hnorm
  have hc1 : rho cs q (simpleRoot i₀) t = 1 := by
    rcases mul_self_eq_one_iff.mp hnorm with h1 | h1
    · exact h1
    · have := hnn t
      linarith
  rw [hc1, one_smul] at hform
  -- `q α_{i₀} = q δ`
  have heq : rho cs q (simpleRoot i₀) = rho cs q δ := by rw [hform, h]
  have heq' := congrArg (rho cs q⁻¹) heq
  rw [rho_inv_rho, rho_inv_rho] at heq'
  exact ⟨i₀, hi₀I, heq'.symm⟩

end LusztigBound
