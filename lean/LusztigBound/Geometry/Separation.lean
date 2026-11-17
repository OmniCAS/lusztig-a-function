/-
The elementary separation lemmas of the paper (§2.2): Lemmas 2.10–2.13. They are statements
about points of the dual space, convex sets, and the two sides of a hyperplane.
-/
import LusztigBound.Geometry.Chambers

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Convexity -/

theorem convex_hyperplane (α : B →₀ ℝ) : Convex ℝ (hyperplane α) := by
  intro f hf g hg a b _ _ _
  have hf' : f α = 0 := hf
  have hg' : g α = 0 := hg
  show (a • f + b • g) α = 0
  simp [hf', hg']

/-- The interior of the Tits cone is convex. -/
theorem convex_titsConeInterior [Finite B] : Convex ℝ (titsConeInterior cs) := by
  intro f hf g hg a b ha hb hab
  rw [mem_titsConeInterior_iff] at hf hg ⊢
  refine (hf.union hg).subset ?_
  rintro γ ⟨hγ, hle⟩
  by_contra hcon
  have h1 : 0 < f γ := by
    by_contra h
    exact hcon (Or.inl ⟨hγ, not_lt.mp h⟩)
  have h2 : 0 < g γ := by
    by_contra h
    exact hcon (Or.inr ⟨hγ, not_lt.mp h⟩)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hle
  rcases lt_or_eq_of_le ha with ha' | ha'
  · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]
  · have hb' : b = 1 := by linarith
    rw [← ha', hb'] at hle
    linarith

/-! ### Lemma 2.10 -/

/-- If `⟨f₁, α⟩ ⟨f₂, α⟩ ≤ 0`, some point of the segment `[f₁, f₂]` lies on `H_α`. -/
theorem exists_convex_combination_apply_eq_zero (α : B →₀ ℝ) {f₁ f₂ : Module.Dual ℝ (B →₀ ℝ)}
    (h : f₁ α * f₂ α ≤ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ (a • f₁ + b • f₂) α = 0 := by
  by_cases h1 : f₁ α = 0
  · exact ⟨1, 0, zero_le_one, le_refl 0, by norm_num, by simp [h1]⟩
  by_cases h2 : f₂ α = 0
  · exact ⟨0, 1, le_refl 0, zero_le_one, by norm_num, by simp [h2]⟩
  -- `f₁ α` and `f₂ α` have opposite signs
  have hlt : f₁ α * f₂ α < 0 := lt_of_le_of_ne h (mul_ne_zero h1 h2)
  have hd : f₂ α - f₁ α ≠ 0 := by
    intro h3
    have h4 : f₂ α = f₁ α := by linarith
    rw [h4] at hlt
    nlinarith [mul_self_nonneg (f₁ α)]
  refine ⟨f₂ α / (f₂ α - f₁ α), -f₁ α / (f₂ α - f₁ α), ?_, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hd with h3 | h3
    · have : f₂ α < 0 := by nlinarith
      exact div_nonneg_of_nonpos this.le h3.le
    · have : 0 < f₂ α := by nlinarith
      exact div_nonneg this.le h3.le
  · rcases lt_or_gt_of_ne hd with h3 | h3
    · have : 0 < f₁ α := by nlinarith
      exact div_nonneg_of_nonpos (by linarith) h3.le
    · have : f₁ α < 0 := by nlinarith
      exact div_nonneg (by linarith) h3.le
  · field_simp
    ring
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- **Lemma 2.10.** Let `A` be a convex subset of `V*` and `P = H_α` a hyperplane. If
`⟨f₁, α⟩ ⟨f₂, α⟩ ≤ 0` for some `f₁, f₂ ∈ A`, then `P ∩ A ≠ ∅`. -/
theorem hyperplane_inter_nonempty_of_convex {A : Set (Module.Dual ℝ (B →₀ ℝ))}
    (hA : Convex ℝ A) (α : B →₀ ℝ) {f₁ f₂ : Module.Dual ℝ (B →₀ ℝ)} (h₁ : f₁ ∈ A) (h₂ : f₂ ∈ A)
    (h : f₁ α * f₂ α ≤ 0) : (hyperplane α ∩ A).Nonempty := by
  obtain ⟨a, b, ha, hb, hab, h0⟩ := exists_convex_combination_apply_eq_zero α h
  exact ⟨a • f₁ + b • f₂, h0, hA h₁ h₂ ha hb hab⟩

/-! ### Lemmas 2.11 and 2.12 -/

/-- **Lemma 2.11.** Let `f₁, f₂ ∈ U°` and `P = H_α`, `P' = H_{α'}` be hyperplanes with
`f₁, f₂ ∉ P ∪ P'`. Assume that `P'` separates `f₁` and `f₂` while `P` does not, and that there
is a point `g ∈ P' ∩ U°` such that `P` separates `g` and `{f₁, f₂}`. Then
`P ∩ P' ∩ U° ≠ ∅`. -/
theorem hyperplane_inter_nonempty_of_separates [Finite B] {α α' : B →₀ ℝ}
    {f₁ f₂ g : Module.Dual ℝ (B →₀ ℝ)} (hf₁ : f₁ ∈ titsConeInterior cs)
    (hf₂ : f₂ ∈ titsConeInterior cs) (h1 : f₁ α' * f₂ α' < 0) (h1' : 0 < f₁ α * f₂ α)
    (hg : g ∈ hyperplane α') (hgU : g ∈ titsConeInterior cs) (h2 : g α * f₁ α < 0) :
    (hyperplane α ∩ hyperplane α' ∩ titsConeInterior cs).Nonempty := by
  -- the point of the segment `[f₁, f₂]` on `P'`
  obtain ⟨a, b, ha, hb, hab, h0⟩ := exists_convex_combination_apply_eq_zero α' h1.le
  have hk : (a • f₁ + b • f₂) ∈ hyperplane α' ∩ titsConeInterior cs :=
    ⟨h0, convex_titsConeInterior cs hf₁ hf₂ ha hb hab⟩
  -- it lies on the side of `P` containing `f₁` and `f₂`, hence opposite to `g`
  have hside : g α * (a • f₁ + b • f₂) α ≤ 0 := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have h3 : g α * f₂ α < 0 := by
      by_contra hcon
      have h4 : 0 ≤ g α * f₂ α := not_lt.mp hcon
      nlinarith [mul_nonneg h4 (mul_self_nonneg (f₁ α)), mul_pos_of_neg_of_neg h2 h2,
        mul_self_nonneg (g α)]
    nlinarith [mul_nonneg ha (neg_nonneg.mpr h2.le), mul_nonneg hb (neg_nonneg.mpr h3.le)]
  obtain ⟨k, hk1, hk2⟩ := hyperplane_inter_nonempty_of_convex
    ((convex_hyperplane α').inter (convex_titsConeInterior cs)) α ⟨hg, hgU⟩ hk hside
  exact ⟨k, ⟨hk1, hk2.1⟩, hk2.2⟩

/-- **Lemma 2.12.** Let `P = H_α`, `P' = H_{α'}` and `f₁, f₂, g₁, g₂ ∈ U°`, none of them on
`P ∪ P'`. Suppose `P'` separates `f₁` and `f₂` while `P` does not, `P'` separates `g₁` and `g₂`
while `P` does not, and `P` separates `{f₁, f₂}` and `{g₁, g₂}`. Then `P ∩ P' ∩ U° ≠ ∅`. -/
theorem hyperplane_inter_nonempty_of_four_points [Finite B] {α α' : B →₀ ℝ}
    {f₁ f₂ g₁ g₂ : Module.Dual ℝ (B →₀ ℝ)} (hf₁ : f₁ ∈ titsConeInterior cs)
    (hf₂ : f₂ ∈ titsConeInterior cs) (hg₁ : g₁ ∈ titsConeInterior cs)
    (hg₂ : g₂ ∈ titsConeInterior cs) (h1 : f₁ α' * f₂ α' < 0) (h1' : 0 < f₁ α * f₂ α)
    (h2 : g₁ α' * g₂ α' < 0) (h2' : 0 < g₁ α * g₂ α) (h3 : g₁ α * f₁ α < 0) :
    (hyperplane α ∩ hyperplane α' ∩ titsConeInterior cs).Nonempty := by
  obtain ⟨a, b, ha, hb, hab, h0⟩ := exists_convex_combination_apply_eq_zero α' h2.le
  refine hyperplane_inter_nonempty_of_separates cs hf₁ hf₂ h1 h1' (g := a • g₁ + b • g₂) h0
    (convex_titsConeInterior cs hg₁ hg₂ ha hb hab) ?_
  -- `a g₁ + b g₂` lies on the side of `P` containing `g₁` and `g₂`
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have h4 : g₂ α * f₁ α < 0 := by
    by_contra hcon
    have h5 : 0 ≤ g₂ α * f₁ α := not_lt.mp hcon
    nlinarith [mul_nonneg h5 (mul_self_nonneg (g₁ α)), mul_pos_of_neg_of_neg h3 h3,
      mul_self_nonneg (f₁ α)]
  rcases lt_or_eq_of_le ha with ha' | ha'
  · nlinarith [mul_pos ha' (neg_pos.mpr h3), mul_nonneg hb (neg_nonneg.mpr h4.le)]
  · have hb' : b = 1 := by linarith
    rw [← ha', hb']
    linarith

/-! ### Lemma 2.13 -/

/-- **Lemma 2.13.** Let `P = H_{α_P}`, `H = H_{α_H}` and `f, g` be points not on `P ∪ H`.
Suppose `f` and `g` lie on the same side of `H`, on different sides of `P`, and `f` and `σ_H f`
lie on different sides of `P`. Then `g` and `σ_H g` lie on the same side of `P`.

Here `⟨σ_H f, α_P⟩ = ⟨f, σ_H α_P⟩`. -/
theorem sameSide_refl_of_separates (αP αH : B →₀ ℝ) {f g : Module.Dual ℝ (B →₀ ℝ)}
    (h1 : 0 < f αH * g αH) (h2 : f αP * g αP < 0) (h3 : f αP * f (refl M αH αP) < 0) :
    0 < g αP * g (refl M αH αP) := by
  rw [refl_apply, map_sub, map_smul, smul_eq_mul] at h3 ⊢
  -- with `k = 2 B(α_H, α_P)`: `a (a - k b) < 0`, `b d > 0`, `a c < 0`, to show `c (c - k d) > 0`
  have hk : 0 < f αP * (2 * bil M αH αP * f αH) := by nlinarith [mul_self_nonneg (f αP)]
  have hc : g αP ≠ 0 := by
    rintro h
    rw [h, mul_zero] at h2
    exact lt_irrefl _ h2
  -- `-(k d)` has the sign of `c`
  have hkd : g αP * (2 * bil M αH αP * g αH) < 0 := by
    have e : (f αP * (2 * bil M αH αP * f αH)) * (f αH * g αH) * (f αP * g αP) =
        (g αP * (2 * bil M αH αP * g αH)) * ((f αP) ^ 2 * (f αH) ^ 2) := by ring
    have hneg : (f αP * (2 * bil M αH αP * f αH)) * (f αH * g αH) * (f αP * g αP) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hk h1) h2
    rw [e] at hneg
    have hpos : 0 ≤ (f αP) ^ 2 * (f αH) ^ 2 := by positivity
    by_contra hcon
    exact absurd hneg (not_lt.mpr (mul_nonneg (not_lt.mp hcon) hpos))
  nlinarith [mul_self_pos.mpr hc]

end LusztigBound
