/-
Theorems 1.4 and 1.5 of the paper in the wording of the main text: intersecting sets of root
hyperplanes (Definition 2.8) and deletion sequences satisfying condition (1.3).

They are deduced from the root-theoretic versions (`exists_twoSpherical_of_path`,
`exists_card_bound_of_twoSpherical`) by Lemma 2.5 and Corollary 2.4.
-/
import LusztigBound.Geometry.TitsCone
import LusztigBound.Roots.TwoSpherical
import LusztigBound.Reduction.Deletion

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Root hyperplanes -/

/-- Distinct positive roots have distinct hyperplanes. -/
theorem eq_of_hyperplane_eq {α β : B →₀ ℝ} (hα : IsPosRoot cs α) (hβ : IsPosRoot cs β)
    (h : hyperplane α = hyperplane β) : α = β := by
  by_contra hne
  have hβα : β ∉ Submodule.span ℝ {α} := by
    intro hmem
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := hβ.1.bil_self
    rw [map_smul, map_smul, LinearMap.smul_apply, hα.1.bil_self] at h1
    simp only [smul_eq_mul, mul_one] at h1
    have ht : t = 1 ∨ t = -1 := by
      have h2 : (t - 1) * (t + 1) = 0 := by
        have : (t - 1) * (t + 1) = t * t - 1 := by ring
        rw [this, h1, sub_self]
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases ht with rfl | rfl
    · exact hne (by rw [one_smul])
    · refine hα.1.not_nonpos_of_nonneg hα.2 fun i => ?_
      have h3 := hβ.2 i
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h3
      linarith
  obtain ⟨f, hfβ, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hβα inferInstance
  have hfα : f α = 0 := by
    have h1 : f α ∈ (Submodule.span ℝ {α}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self α)
    rw [hf] at h1
    exact (Submodule.mem_bot ℝ).mp h1
  have h2 : f ∈ hyperplane β := by
    rw [← h]
    exact hfα
  exact hfβ h2

/-! ### Theorem 1.5 -/

/-- **Theorem 1.5.** For a Coxeter group of finite rank there is a constant `M` such that
`|𝔔| ≤ M` for every intersecting set `𝔔`. -/
theorem exists_encard_bound_of_isIntersecting [Finite B] :
    ∃ K : ℕ, ∀ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))), IsIntersecting cs 𝔔 → 𝔔.encard ≤ K := by
  classical
  obtain ⟨K, hK⟩ := exists_card_bound_of_twoSpherical cs
  refine ⟨K, fun 𝔔 h𝔔 => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ((K + 1 : ℕ) : ℕ∞) ≤ 𝔔.encard := by
    push_cast
    exact Order.add_one_le_of_lt hlt
  obtain ⟨t, ht𝔔, htcard⟩ := Set.exists_subset_encard_eq h1
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
  -- choose a positive root for every hyperplane of `𝔔`
  have hex : ∀ H, H ∈ 𝔔 → ∃ α, IsPosRoot cs α ∧ H = hyperplane α := fun H hH => h𝔔.1 hH
  choose! r hr1 hr2 using hex
  have hinj : Set.InjOn r t := by
    intro H₁ h₁ H₂ h₂ h12
    rw [hr2 H₁ (ht𝔔 h₁), hr2 H₂ (ht𝔔 h₂), h12]
  have hQ : TwoSpherical cs (htfin.toFinset.image r) := by
    constructor
    · intro γ hγ
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hγ
      exact hr1 H (ht𝔔 ((Set.Finite.mem_toFinset htfin).mp hH))
    · intro γ hγ δ hδ hne
      obtain ⟨H₁, hH₁, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨H₂, hH₂, rfl⟩ := Finset.mem_image.mp hδ
      have h₁ := ht𝔔 ((Set.Finite.mem_toFinset htfin).mp hH₁)
      have h₂ := ht𝔔 ((Set.Finite.mem_toFinset htfin).mp hH₂)
      have h3 := h𝔔.2 H₁ h₁ H₂ h₂
      rw [hr2 H₁ h₁, hr2 H₂ h₂] at h3
      exact (hyperplane_inter_nonempty_iff cs (hr1 H₁ h₁) (hr1 H₂ h₂) hne).mp h3
  have hcard : (htfin.toFinset.image r).card = K + 1 := by
    rw [Finset.card_image_of_injOn (by simpa using hinj)]
    have h2 := htfin.encard_eq_coe_toFinset_card
    rw [htcard] at h2
    exact_mod_cast h2.symm
  have := hK _ hQ
  omega

/-! ### Theorem 1.4 -/

/-- Theorem 1.4 for deletion paths: a deletion path with `p` stays along a reduced word gives
an intersecting set of cardinality `p`. -/
theorem exists_isIntersecting_of_path [Finite B] {x z : W} {ω : List B} {p : ℕ}
    (hω : cs.IsReduced ω) (h : Path cs x ω p z) :
    ∃ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))), IsIntersecting cs 𝔔 ∧ 𝔔.encard = p := by
  obtain ⟨Q, hQ, hcard, -⟩ := exists_twoSpherical_of_path cs hω h
  refine ⟨hyperplane '' (Q : Set (B →₀ ℝ)), ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    exact ⟨α, hQ.1 α hα, rfl⟩
  · rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
    by_cases hαβ : α = β
    · subst hαβ
      obtain ⟨f, hf1, hf2⟩ := hyperplane_inter_titsConeInterior_nonempty cs (hQ.1 α hα).1
      exact ⟨f, ⟨hf1, hf1⟩, hf2⟩
    · exact (hyperplane_inter_nonempty_iff cs (hQ.1 α hα) (hQ.1 β hβ) hαβ).mpr
        (hQ.2 α hα β hβ hαβ)
  · rw [Set.InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard, hcard]
    intro α hα β hβ hab
    exact eq_of_hyperplane_eq cs (hQ.1 α hα) (hQ.1 β hβ) hab

/-! ### Theorem 1.4 for deletion sequences -/

/-- **Theorem B.1** for deletion sequences: a deletion sequence `I` gives a 2-spherical set
`Q ⊆ N(y) ∩ N(z_I)` with `|Q| = |I|`. -/
theorem exists_twoSpherical_of_isDeletionSequence {x : W} {ω : List B} (hω : cs.IsReduced ω)
    {I : Finset ℕ} (h : IsDeletionSequence cs x ω I) :
    ∃ Q : Finset (B →₀ ℝ), TwoSpherical cs Q ∧ Q.card = I.card ∧
      ∀ γ ∈ Q, IsInversion cs (cs.wordProd ω) γ ∧
        IsInversion cs (x * cs.wordProd (deleteFrom I 0 ω)) γ :=
  exists_twoSpherical_of_path cs hω (path_of_isDeletionSequence cs h)

/-- **Theorem 1.4.** Let `y = s₀ s₁ ⋯ s_{k-1}` be a reduced expression and let `I` be a set of
positions such that condition (1.3) holds. Then there is an intersecting set `𝔔` with
`|𝔔| = |I|`. -/
theorem exists_isIntersecting_of_isDeletionSequence [Finite B] {x : W} {ω : List B}
    (hω : cs.IsReduced ω) {I : Finset ℕ} (h : IsDeletionSequence cs x ω I) :
    ∃ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))), IsIntersecting cs 𝔔 ∧ 𝔔.encard = I.card :=
  exists_isIntersecting_of_path cs hω (path_of_isDeletionSequence cs h)

end LusztigBound
