/-
The number `N_L(W)` of Conjecture 1.1 is well defined (the maximum is attained in finite rank),
and §5.1 of the paper: for a finite Coxeter group every intersecting set has at most `N(W)`
elements, i.e. `N'(W) ≤ N(W)`.
-/
import LusztigBound.Defs.Conjecture
import LusztigBound.Geometry.Chambers

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### `N_L(W)` is a maximum -/

theorem WeightFunction.map_one (L : WeightFunction cs) : L 1 = 0 := by
  have h := L.map_mul_of_length_add 1 1 (by simp)
  rw [mul_one] at h
  have h' : L.toFun 1 = 0 := by omega
  exact h'

theorem zero_mem_longestWeights (L : WeightFunction cs) : 0 ∈ longestWeights cs L := by
  have hbot : parabolic cs (∅ : Set B) = ⊥ := by
    unfold parabolic
    rw [Set.image_empty, Subgroup.closure_empty]
  refine ⟨∅, 1, ?_, ⟨?_, ?_⟩, L.map_one cs⟩
  · rw [hbot]
    exact Set.finite_singleton 1
  · exact Subgroup.one_mem _
  · intro u hu
    rw [hbot, Subgroup.mem_bot] at hu
    rw [hu]

theorem finite_longestWeights [Finite B] (L : WeightFunction cs) :
    (longestWeights cs L).Finite := by
  have h : longestWeights cs L ⊆ ⋃ I ∈ {I : Set B | (parabolic cs I : Set W).Finite},
      L.toFun '' (parabolic cs I : Set W) := by
    rintro n ⟨I, w, hfin, hw, rfl⟩
    exact Set.mem_biUnion (show I ∈ {I : Set B | (parabolic cs I : Set W).Finite} from hfin)
      ⟨w, hw.1, rfl⟩
  exact (Set.Finite.biUnion (Set.toFinite _) fun I hI => Set.Finite.image _ hI).subset h

/-- For a Coxeter group of finite rank, `N_L(W)` is the greatest of the numbers `L(w_I)`. -/
theorem isGreatest_nL [Finite B] (L : WeightFunction cs) :
    IsGreatest (longestWeights cs L) (nL cs L) :=
  ⟨Nat.sSup_mem ⟨0, zero_mem_longestWeights cs L⟩ (finite_longestWeights cs L).bddAbove,
    fun _ hn => le_csSup (finite_longestWeights cs L).bddAbove hn⟩

/-! ### §5.1: finite type -/

/-- The longest element of a finite Coxeter group sends every positive root to a negative
root. -/
theorem isInversion_of_forall_length_le {w₀ : W} (h : ∀ u, cs.length u ≤ cs.length w₀)
    {γ : B →₀ ℝ} (hγ : IsPosRoot cs γ) : IsInversion cs w₀ γ := by
  refine ⟨hγ, fun j => ?_⟩
  have hs : ∀ i, Nonpos (rho cs w₀ (simpleRoot i)) := fun i => by
    apply nonpos_rho_simpleRoot
    show cs.length (w₀ * cs.simple i) < cs.length w₀
    rcases cs.length_mul_simple w₀ i with h1 | h1
    · have := h (w₀ * cs.simple i)
      omega
    · omega
  -- the functional `v ↦ -(w₀ v)_j` is nonnegative on the simple roots
  have hg := dual_nonneg_of_nonneg
    (g := -((Finsupp.lapply j : (B →₀ ℝ) →ₗ[ℝ] ℝ).comp (rho cs w₀)))
    (fun i => by
      show 0 ≤ -(rho cs w₀ (simpleRoot i) j)
      exact neg_nonneg.mpr (hs i j)) hγ.nonneg
  have hg' : 0 ≤ -(rho cs w₀ γ j) := hg
  exact neg_nonneg.mp hg'

/-- **§5.1.** If `W` is finite, then `|𝔓| = |Φ⁺| = N(W)`, hence `|𝔔| ≤ N(W)` for every
intersecting set `𝔔`: `N'(W) ≤ N(W)`. Here `N(W) = N_ℓ(W)`. -/
theorem encard_le_nL_of_finite [Finite B] [Finite W]
    {𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ)))} (h𝔔 : IsIntersecting cs 𝔔) :
    𝔔.encard ≤ nL cs (WeightFunction.ofLength cs) := by
  obtain ⟨w₀, hw₀⟩ := Finite.exists_max fun u : W => cs.length u
  -- `|Φ⁺| = ℓ(w₀)`
  have hpos : {γ : B →₀ ℝ | IsPosRoot cs γ} = {γ : B →₀ ℝ | IsInversion cs w₀ γ} := by
    ext γ
    exact ⟨fun hγ => isInversion_of_forall_length_le cs hw₀ hγ, fun hγ => hγ.isPosRoot⟩
  have hfin : {γ : B →₀ ℝ | IsPosRoot cs γ}.Finite := by
    rw [hpos]
    exact finite_setOf_isInversion cs w₀
  have hcard : {γ : B →₀ ℝ | IsPosRoot cs γ}.encard = cs.length w₀ := by
    rw [← hfin.cast_ncard_eq, hpos, ncard_setOf_isInversion cs _ w₀ rfl]
  -- `ℓ(w₀) ≤ N(W)`
  have hmem : cs.length w₀ ∈ longestWeights cs (WeightFunction.ofLength cs) := by
    have htop : parabolic cs (Set.univ : Set B) = ⊤ := by
      unfold parabolic
      rw [Set.image_univ, cs.subgroup_closure_range_simple]
    refine ⟨Set.univ, w₀, Set.toFinite _, ⟨?_, fun u _ => hw₀ u⟩, rfl⟩
    rw [htop]
    exact Subgroup.mem_top w₀
  have hle : cs.length w₀ ≤ nL cs (WeightFunction.ofLength cs) :=
    (isGreatest_nL cs _).2 hmem
  -- `𝔔 ⊆ 𝔓`, and `𝔓` is the image of `Φ⁺`
  have hsub : 𝔔 ⊆ hyperplane '' {γ : B →₀ ℝ | IsPosRoot cs γ} := by
    intro P hP
    obtain ⟨γ, hγ, rfl⟩ := h𝔔.1 hP
    exact ⟨γ, hγ, rfl⟩
  calc 𝔔.encard ≤ (hyperplane '' {γ : B →₀ ℝ | IsPosRoot cs γ}).encard := Set.encard_le_encard hsub
    _ ≤ {γ : B →₀ ℝ | IsPosRoot cs γ}.encard := Set.encard_image_le _ _
    _ = cs.length w₀ := hcard
    _ ≤ nL cs (WeightFunction.ofLength cs) := by exact_mod_cast hle

end LusztigBound
