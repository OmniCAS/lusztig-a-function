/-
The root system `Φ = Φ⁺ ⊔ Φ⁻` (paper, §2.1): dichotomy, reflections along roots, the action
of a simple reflection on positive roots, finiteness of inversion sets, and the dominance
order (paper, Appendix B).
-/
import LusztigBound.Roots.Basic

namespace LusztigBound

open Real CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Roots -/

theorem isRoot_simpleRoot (i : B) : IsRoot cs (simpleRoot i) := ⟨1, i, by simp⟩

theorem isPosRoot_simpleRoot (i : B) : IsPosRoot cs (simpleRoot i) :=
  ⟨isRoot_simpleRoot cs i, nonneg_simpleRoot i⟩

variable {cs}

theorem IsRoot.map_rho {γ : B →₀ ℝ} (h : IsRoot cs γ) (w : W) : IsRoot cs (rho cs w γ) := by
  obtain ⟨u, i, rfl⟩ := h
  exact ⟨w * u, i, by rw [rho_mul]⟩

theorem IsRoot.bil_self {γ : B →₀ ℝ} (h : IsRoot cs γ) : bil M γ γ = 1 := by
  obtain ⟨u, i, rfl⟩ := h
  rw [bil_rho, bil_simpleRoot_self]

theorem IsRoot.ne_zero {γ : B →₀ ℝ} (h : IsRoot cs γ) : γ ≠ 0 := by
  rintro rfl
  have := h.bil_self
  simp at this

theorem IsRoot.neg {γ : B →₀ ℝ} (h : IsRoot cs γ) : IsRoot cs (-γ) := by
  obtain ⟨u, i, rfl⟩ := h
  exact ⟨u * cs.simple i, i, by rw [rho_mul, rho_simple_simpleRoot, map_neg]⟩

/-- Every root is positive or negative. -/
theorem IsRoot.nonneg_or_nonpos {γ : B →₀ ℝ} (h : IsRoot cs γ) : Nonneg γ ∨ Nonpos γ := by
  obtain ⟨u, i, rfl⟩ := h
  by_cases hd : cs.IsRightDescent u i
  · exact Or.inr (nonpos_rho_simpleRoot cs hd)
  · exact Or.inl (nonneg_rho_simpleRoot cs hd)

theorem IsRoot.not_nonpos_of_nonneg {γ : B →₀ ℝ} (h : IsRoot cs γ) (h1 : Nonneg γ) :
    ¬Nonpos γ := fun h2 => h.ne_zero (eq_zero_of_nonneg_of_nonpos h1 h2)

theorem IsRoot.not_nonneg_of_nonpos {γ : B →₀ ℝ} (h : IsRoot cs γ) (h1 : Nonpos γ) :
    ¬Nonneg γ := fun h2 => h.ne_zero (eq_zero_of_nonneg_of_nonpos h2 h1)

theorem IsRoot.nonneg_of_not_nonpos {γ : B →₀ ℝ} (h : IsRoot cs γ) (h1 : ¬Nonpos γ) :
    Nonneg γ := h.nonneg_or_nonpos.resolve_right h1

theorem IsRoot.nonpos_of_not_nonneg {γ : B →₀ ℝ} (h : IsRoot cs γ) (h1 : ¬Nonneg γ) :
    Nonpos γ := h.nonneg_or_nonpos.resolve_left h1

/-- A right descent is detected by the sign of `w α_i` (paper, Lemma 2.2(3)). -/
theorem isRightDescent_iff_nonpos {w : W} {i : B} :
    cs.IsRightDescent w i ↔ Nonpos (rho cs w (simpleRoot i)) := by
  refine ⟨nonpos_rho_simpleRoot cs, fun h => ?_⟩
  by_contra hd
  exact ((isRoot_simpleRoot cs i).map_rho w).not_nonpos_of_nonneg (nonneg_rho_simpleRoot cs hd) h

theorem not_isRightDescent_iff_nonneg {w : W} {i : B} :
    ¬cs.IsRightDescent w i ↔ Nonneg (rho cs w (simpleRoot i)) := by
  refine ⟨nonneg_rho_simpleRoot cs, fun h hd => ?_⟩
  exact ((isRoot_simpleRoot cs i).map_rho w).not_nonpos_of_nonneg h (nonpos_rho_simpleRoot cs hd)

/-! ### Reflections along roots -/

theorem refl_neg (γ : B →₀ ℝ) : refl M (-γ) = refl M γ := by
  refine LinearMap.ext fun v => ?_
  simp only [refl_apply, map_neg, LinearMap.neg_apply]
  module

/-- The reflection along a root `γ = u α_i` is the action of `u s_i u⁻¹`. -/
theorem IsRoot.exists_rho_eq_refl {γ : B →₀ ℝ} (h : IsRoot cs γ) :
    ∃ t : W, rho cs t = refl M γ := by
  obtain ⟨u, i, rfl⟩ := h
  refine ⟨u * cs.simple i * u⁻¹, LinearMap.ext fun v => ?_⟩
  rw [rho_mul, rho_mul, rho_simple, refl_apply, refl_apply, map_sub, map_smul, rho_rho_inv,
    bil_rho_left]

theorem IsRoot.map_refl {γ δ : B →₀ ℝ} (hγ : IsRoot cs γ) (hδ : IsRoot cs δ) :
    IsRoot cs (refl M γ δ) := by
  obtain ⟨t, ht⟩ := hγ.exists_rho_eq_refl
  rw [← ht]
  exact hδ.map_rho t

/-! ### Positive roots and a simple reflection -/

theorem IsPosRoot.isRoot {γ : B →₀ ℝ} (h : IsPosRoot cs γ) : IsRoot cs γ := h.1

theorem IsPosRoot.nonneg {γ : B →₀ ℝ} (h : IsPosRoot cs γ) : Nonneg γ := h.2

/-- A simple reflection `s_i` permutes the positive roots other than `α_i`. -/
theorem IsPosRoot.refl_simpleRoot {γ : B →₀ ℝ} {i : B} (h : IsPosRoot cs γ)
    (hne : γ ≠ simpleRoot i) : IsPosRoot cs (refl M (simpleRoot i) γ) := by
  have hroot : IsRoot cs (refl M (simpleRoot i) γ) := (isRoot_simpleRoot cs i).map_refl h.1
  refine ⟨hroot, hroot.nonneg_of_not_nonpos fun hnp => hne ?_⟩
  -- all coordinates of `γ` other than the `i`-th vanish
  have h0 : ∀ j, j ≠ i → γ j = 0 := by
    intro j hj
    have h1 := hnp j
    rw [refl_apply] at h1
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      simpleRoot_apply_of_ne (Ne.symm hj), mul_zero, sub_zero] at h1
    exact le_antisymm h1 (h.2 j)
  have hγ : γ = Finsupp.single i (γ i) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [h0 j hj, Finsupp.single_eq_of_ne hj]
  have h1 : bil M γ γ = γ i * γ i := by
    conv_lhs => rw [hγ]
    rw [bil_single_single, M.diagonal]
    simp
  rw [h.1.bil_self] at h1
  have h2 : γ i = 1 := by nlinarith [h.2 i]
  rw [hγ, h2]
  rfl

/-! ### Inversion sets -/

theorem IsInversion.isPosRoot {w : W} {γ : B →₀ ℝ} (h : IsInversion cs w γ) : IsPosRoot cs γ :=
  h.1

theorem IsInversion.nonpos {w : W} {γ : B →₀ ℝ} (h : IsInversion cs w γ) :
    Nonpos (rho cs w γ) := h.2

theorem isInversion_iff {w : W} {γ : B →₀ ℝ} :
    IsInversion cs w γ ↔ IsPosRoot cs γ ∧ Nonpos (rho cs w γ) := Iff.rfl

/-- `α_i ∈ N(w)` iff `i` is a right descent of `w`. -/
theorem isInversion_simpleRoot_iff {w : W} {i : B} :
    IsInversion cs w (simpleRoot i) ↔ cs.IsRightDescent w i := by
  rw [isInversion_iff, isRightDescent_iff_nonpos]
  exact ⟨fun h => h.2, fun h => ⟨isPosRoot_simpleRoot cs i, h⟩⟩

variable (cs) in
/-- Inversion sets are finite (in fact `|N(w)| = ℓ(w)`). -/
theorem finite_setOf_isInversion (w : W) : {γ : B →₀ ℝ | IsInversion cs w γ}.Finite := by
  refine cs.simple_induction_right (p := fun w => {γ : B →₀ ℝ | IsInversion cs w γ}.Finite) w
    ?_ (fun w i ih => ?_)
  · have h0 : {γ : B →₀ ℝ | IsInversion cs 1 γ} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro γ ⟨h1, h2⟩
      rw [rho_one] at h2
      exact h1.1.not_nonpos_of_nonneg h1.2 h2
    rw [h0]
    exact Set.finite_empty
  · refine ((ih.image (refl M (simpleRoot i))).insert (simpleRoot i)).subset ?_
    rintro γ ⟨h1, h2⟩
    by_cases hγ : γ = simpleRoot i
    · exact Set.mem_insert_iff.mpr (Or.inl hγ)
    · refine Set.mem_insert_iff.mpr (Or.inr ⟨refl M (simpleRoot i) γ, ⟨h1.refl_simpleRoot hγ, ?_⟩,
        refl_refl (bil_simpleRoot_self M i) γ⟩)
      rw [rho_mul, rho_simple] at h2
      exact h2

/-! ### Faithfulness -/

variable (cs) in
/-- The geometric representation is faithful. -/
theorem rho_injective : Function.Injective (rho cs) := by
  refine (injective_iff_map_eq_one (rho cs)).mpr fun w hw => ?_
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have h1 := nonpos_rho_simpleRoot cs hi i
  rw [hw, Module.End.one_apply, simpleRoot_apply_self] at h1
  linarith

variable (cs) in
theorem rho_conj_simple (w : W) (j : B) :
    rho cs (w * cs.simple j * w⁻¹) = refl M (rho cs w (simpleRoot j)) := by
  refine LinearMap.ext fun v => ?_
  rw [rho_mul, rho_mul, rho_simple, refl_apply, refl_apply, map_sub, map_smul, rho_rho_inv,
    bil_rho_left]

/-! ### The dominance order -/

theorem dom_refl (γ : B →₀ ℝ) : Dom cs γ γ := fun _ h => h

theorem Dom.trans {γ δ ε : B →₀ ℝ} (h1 : Dom cs γ δ) (h2 : Dom cs δ ε) : Dom cs γ ε :=
  fun w h => h2 w (h1 w h)

/-- Dominance is `W`-invariant (paper, Lemma B.2(1)). -/
theorem Dom.map_rho {γ δ : B →₀ ℝ} (h : Dom cs γ δ) (u : W) :
    Dom cs (rho cs u γ) (rho cs u δ) := by
  intro w hw
  rw [← rho_mul] at hw ⊢
  exact h _ hw

theorem Dom.map_refl_simpleRoot {γ δ : B →₀ ℝ} (h : Dom cs γ δ) (i : B) :
    Dom cs (refl M (simpleRoot i) γ) (refl M (simpleRoot i) δ) := by
  have := h.map_rho (cs.simple i)
  rwa [rho_simple] at this

/-- If `-γ` dominates `-δ`, then `δ` dominates `γ` (for roots). -/
theorem Dom.of_neg {γ δ : B →₀ ℝ} (hγ : IsRoot cs γ) (hδ : IsRoot cs δ)
    (h : Dom cs (-γ) (-δ)) : Dom cs δ γ := by
  intro w hw
  refine (hγ.map_rho w).nonpos_of_not_nonneg fun hn => ?_
  have h1 := h w (by rw [map_neg]; exact hn.neg)
  rw [map_neg] at h1
  exact (hδ.map_rho w).not_nonneg_of_nonpos hw (nonpos_neg_iff.mp h1)

/-- If `γ` dominates a positive root, then `γ` is positive (for roots). -/
theorem Dom.nonneg {γ δ : B →₀ ℝ} (hγ : IsRoot cs γ) (hδ : IsPosRoot cs δ) (h : Dom cs γ δ) :
    Nonneg γ := by
  refine hγ.nonneg_of_not_nonpos fun hn => ?_
  have h1 := h 1 (by rwa [rho_one])
  rw [rho_one] at h1
  exact hδ.1.not_nonpos_of_nonneg hδ.2 h1

end LusztigBound
