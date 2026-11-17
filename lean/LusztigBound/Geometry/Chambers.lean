/-
Chambers and separation (paper, §2.1): the sign of a root on a chamber, Lemma 2.2, the
cardinality of inversion sets, and the `W`-invariance of intersecting sets (Remark 2.9).
-/
import LusztigBound.Geometry.Intersecting

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Signs of roots on chambers -/

theorem coordSum_mem_fundChamber :
    (coordSum : Module.Dual ℝ (B →₀ ℝ)) ∈ fundChamber B := fun i => by simp

theorem chamber_nonempty (w : W) : (chamber cs w).Nonempty :=
  ⟨_, Set.mem_image_of_mem _ coordSum_mem_fundChamber⟩

theorem chamber_one : chamber cs 1 = fundChamber B := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h1 : dualAct cs 1 g = g := by
      ext v
      simp [dualAct]
    rwa [h1]
  · intro hf
    refine ⟨f, hf, ?_⟩
    ext v
    simp [dualAct]

theorem rho_ne_zero (w : W) {γ : B →₀ ℝ} (h : γ ≠ 0) : rho cs w γ ≠ 0 := by
  intro h0
  apply h
  rw [← rho_inv_rho cs w γ, h0, map_zero]

/-- A point of the chamber `wC` is positive on a vector `γ ≠ 0` with `w⁻¹ γ ≥ 0`. -/
theorem pos_of_mem_chamber {w : W} {f : Module.Dual ℝ (B →₀ ℝ)} (hf : f ∈ chamber cs w)
    {γ : B →₀ ℝ} (hγ : Nonneg (rho cs w⁻¹ γ)) (h0 : γ ≠ 0) : 0 < f γ := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact dual_pos_of_nonneg hg hγ (rho_ne_zero cs w⁻¹ h0)

/-- A point of the chamber `wC` is negative on a vector `γ ≠ 0` with `w⁻¹ γ ≤ 0`. -/
theorem neg_of_mem_chamber {w : W} {f : Module.Dual ℝ (B →₀ ℝ)} (hf : f ∈ chamber cs w)
    {γ : B →₀ ℝ} (hγ : Nonpos (rho cs w⁻¹ γ)) (h0 : γ ≠ 0) : f γ < 0 := by
  have h1 := pos_of_mem_chamber cs hf (γ := -γ) (by rw [map_neg]; exact hγ.neg)
    (neg_ne_zero.mpr h0)
  rw [map_neg] at h1
  linarith

/-- A root hyperplane `H_γ` separates the chambers `xC` and `yC` iff the roots `x⁻¹ γ` and
`y⁻¹ γ` have opposite signs. -/
theorem separates_chamber_iff {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (x y : W) :
    Separates γ (chamber cs x) (chamber cs y) ↔
      (Nonneg (rho cs x⁻¹ γ) ∧ Nonpos (rho cs y⁻¹ γ)) ∨
        (Nonpos (rho cs x⁻¹ γ) ∧ Nonneg (rho cs y⁻¹ γ)) := by
  have h0 := hγ.ne_zero
  constructor
  · intro h
    obtain ⟨f, hf⟩ := chamber_nonempty cs x
    obtain ⟨g, hg⟩ := chamber_nonempty cs y
    have hfg := h f hf g hg
    rcases (hγ.map_rho x⁻¹).nonneg_or_nonpos with hx | hx <;>
    rcases (hγ.map_rho y⁻¹).nonneg_or_nonpos with hy | hy
    · exfalso
      nlinarith [pos_of_mem_chamber cs hf hx h0, pos_of_mem_chamber cs hg hy h0]
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · exfalso
      nlinarith [neg_of_mem_chamber cs hf hx h0, neg_of_mem_chamber cs hg hy h0]
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) f hf g hg
    · exact mul_neg_of_pos_of_neg (pos_of_mem_chamber cs hf hx h0) (neg_of_mem_chamber cs hg hy h0)
    · exact mul_neg_of_neg_of_pos (neg_of_mem_chamber cs hf hx h0) (pos_of_mem_chamber cs hg hy h0)

/-- The chambers `xC` and `yC` lie on the same side of `H_γ` iff the roots `x⁻¹ γ` and `y⁻¹ γ`
have the same sign. -/
theorem sameSide_chamber_iff {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (x y : W) :
    SameSide γ (chamber cs x) (chamber cs y) ↔
      (Nonneg (rho cs x⁻¹ γ) ∧ Nonneg (rho cs y⁻¹ γ)) ∨
        (Nonpos (rho cs x⁻¹ γ) ∧ Nonpos (rho cs y⁻¹ γ)) := by
  have h0 := hγ.ne_zero
  constructor
  · intro h
    obtain ⟨f, hf⟩ := chamber_nonempty cs x
    obtain ⟨g, hg⟩ := chamber_nonempty cs y
    have hfg := h f hf g hg
    rcases (hγ.map_rho x⁻¹).nonneg_or_nonpos with hx | hx <;>
    rcases (hγ.map_rho y⁻¹).nonneg_or_nonpos with hy | hy
    · exact Or.inl ⟨hx, hy⟩
    · exfalso
      nlinarith [pos_of_mem_chamber cs hf hx h0, neg_of_mem_chamber cs hg hy h0]
    · exfalso
      nlinarith [neg_of_mem_chamber cs hf hx h0, pos_of_mem_chamber cs hg hy h0]
    · exact Or.inr ⟨hx, hy⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) f hf g hg
    · exact mul_pos (pos_of_mem_chamber cs hf hx h0) (pos_of_mem_chamber cs hg hy h0)
    · exact mul_pos_of_neg_of_neg (neg_of_mem_chamber cs hf hx h0)
        (neg_of_mem_chamber cs hg hy h0)

/-- For a root hyperplane, two chambers are either separated or on the same side. -/
theorem separates_or_sameSide_chamber {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (x y : W) :
    Separates γ (chamber cs x) (chamber cs y) ∨ SameSide γ (chamber cs x) (chamber cs y) := by
  rw [separates_chamber_iff cs hγ, sameSide_chamber_iff cs hγ]
  rcases (hγ.map_rho x⁻¹).nonneg_or_nonpos with hx | hx <;>
  rcases (hγ.map_rho y⁻¹).nonneg_or_nonpos with hy | hy
  · exact Or.inr (Or.inl ⟨hx, hy⟩)
  · exact Or.inl (Or.inl ⟨hx, hy⟩)
  · exact Or.inl (Or.inr ⟨hx, hy⟩)
  · exact Or.inr (Or.inr ⟨hx, hy⟩)

/-! ### Hyperplanes under the action of `W` -/

theorem dualAct_image_hyperplane (w : W) (α : B →₀ ℝ) :
    dualAct cs w '' hyperplane α = hyperplane (rho cs w α) := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    show (dualAct cs w g) (rho cs w α) = 0
    simp only [dualAct, LinearMap.comp_apply, rho_inv_rho]
    exact hg
  · intro hf
    refine ⟨dualAct cs w⁻¹ f, ?_, ?_⟩
    · show (dualAct cs w⁻¹ f) α = 0
      simp only [dualAct, LinearMap.comp_apply, inv_inv]
      exact hf
    · ext v
      simp [dualAct]

theorem hyperplane_neg (α : B →₀ ℝ) : hyperplane (-α) = hyperplane α := by
  ext f
  simp [hyperplane]

/-! ### Lemma 2.2 -/

/-- **Lemma 2.2(2).** The only root hyperplane separating `xC` and `x s C` is `x H_{α_s}`:
a root `γ` has `H_γ` separating them iff `γ = ± x α_s`. -/
theorem separates_chamber_mul_simple_iff {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (x : W) (i : B) :
    Separates γ (chamber cs x) (chamber cs (x * cs.simple i)) ↔
      γ = rho cs x (simpleRoot i) ∨ γ = -rho cs x (simpleRoot i) := by
  have hδ : IsRoot cs (rho cs x⁻¹ γ) := hγ.map_rho _
  have hinv : rho cs (x * cs.simple i)⁻¹ γ = refl M (simpleRoot i) (rho cs x⁻¹ γ) := by
    rw [mul_inv_rev, cs.inv_simple, rho_mul, rho_simple]
  have hss := refl_refl (bil_simpleRoot_self M i)
  have key1 : rho cs x⁻¹ γ = simpleRoot i ↔ γ = rho cs x (simpleRoot i) := by
    constructor
    · intro h
      rw [← h, rho_rho_inv]
    · intro h
      rw [h, rho_inv_rho]
  have key2 : rho cs x⁻¹ γ = -simpleRoot i ↔ γ = -rho cs x (simpleRoot i) := by
    constructor
    · intro h
      rw [← map_neg, ← h, rho_rho_inv]
    · intro h
      rw [h, map_neg, rho_inv_rho]
  rw [separates_chamber_iff cs hγ, hinv, ← key1, ← key2]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      by_contra hne
      have h3 := IsPosRoot.refl_simpleRoot (cs := cs) ⟨hδ, h1⟩ hne
      exact h3.1.not_nonpos_of_nonneg h3.2 h2
    · right
      have hneg : -rho cs x⁻¹ γ = simpleRoot i := by
        by_contra hne
        have h3 := IsPosRoot.refl_simpleRoot (cs := cs) ⟨hδ.neg, h1.neg⟩ hne
        rw [map_neg] at h3
        exact h3.1.not_nonpos_of_nonneg h3.2 h2.neg
      rw [← hneg, neg_neg]
  · rintro (h | h)
    · left
      rw [h, refl_self (bil_simpleRoot_self M i)]
      exact ⟨nonneg_simpleRoot i, (nonneg_simpleRoot i).neg⟩
    · right
      rw [h, map_neg, refl_self (bil_simpleRoot_self M i), neg_neg]
      exact ⟨(nonneg_simpleRoot i).neg, nonneg_simpleRoot i⟩

/-- **Lemma 2.2(3).** The following are equivalent: `x s < x`; `x α_s ∈ Φ⁻`; the hyperplane
`x H_{α_s}` separates `C` and `xC`. -/
theorem isRightDescent_tfae (x : W) (i : B) :
    List.TFAE [cs.IsRightDescent x i, Nonpos (rho cs x (simpleRoot i)),
      Separates (rho cs x (simpleRoot i)) (fundChamber B) (chamber cs x)] := by
  have hroot : IsRoot cs (rho cs x (simpleRoot i)) := (isRoot_simpleRoot cs i).map_rho x
  tfae_have 1 ↔ 2 := isRightDescent_iff_nonpos
  tfae_have 2 ↔ 3 := by
    rw [← chamber_one cs, separates_chamber_iff cs hroot, inv_one, rho_one, rho_inv_rho]
    constructor
    · intro h
      exact Or.inr ⟨h, nonneg_simpleRoot i⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h ((isRoot_simpleRoot cs i).not_nonpos_of_nonneg (nonneg_simpleRoot i))
      · exact h
  tfae_finish

/-- Two root hyperplanes coincide iff the roots agree up to sign. -/
theorem hyperplane_eq_iff {α β : B →₀ ℝ} (hα : IsPosRoot cs α) (hβ : IsRoot cs β) :
    hyperplane α = hyperplane β ↔ α = β ∨ α = -β := by
  constructor
  · intro h
    rcases hβ.nonneg_or_nonpos with hn | hn
    · exact Or.inl (eq_of_hyperplane_eq cs hα ⟨hβ, hn⟩ h)
    · refine Or.inr (eq_of_hyperplane_eq cs hα ⟨hβ.neg, hn.neg⟩ ?_)
      rw [h, hyperplane_neg]
  · rintro (rfl | rfl)
    · rfl
    · exact hyperplane_neg β

/-- **Lemma 2.2(2).** The only hyperplane in `𝔓` separating `xC` and `x s C` is `x H_{α_s}`. -/
theorem separates_chamber_mul_simple_iff_hyperplane {α : B →₀ ℝ} (hα : IsPosRoot cs α) (x : W)
    (i : B) :
    Separates α (chamber cs x) (chamber cs (x * cs.simple i)) ↔
      hyperplane α = dualAct cs x '' hyperplane (simpleRoot i) := by
  rw [dualAct_image_hyperplane, hyperplane_eq_iff cs hα ((isRoot_simpleRoot cs i).map_rho x),
    separates_chamber_mul_simple_iff cs hα.1]

/-! ### The cardinality of inversion sets -/

/-- If `w s > w`, then `N(w s) = s N(w) ⊔ {α_s}`. -/
theorem setOf_isInversion_mul_simple {w : W} {i : B} (h : ¬cs.IsRightDescent w i) :
    {γ : B →₀ ℝ | IsInversion cs (w * cs.simple i) γ} =
      insert (simpleRoot i) (refl M (simpleRoot i) '' {γ : B →₀ ℝ | IsInversion cs w γ}) := by
  have hss := refl_refl (bil_simpleRoot_self M i)
  ext γ
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hγ : γ = simpleRoot i
    · exact Set.mem_insert_iff.mpr (Or.inl hγ)
    · refine Set.mem_insert_iff.mpr (Or.inr ⟨refl M (simpleRoot i) γ,
        ⟨h1.refl_simpleRoot hγ, ?_⟩, hss γ⟩)
      rw [rho_mul, rho_simple] at h2
      exact h2
  · intro hγ
    rcases Set.mem_insert_iff.mp hγ with rfl | ⟨δ, hδ, rfl⟩
    · refine ⟨isPosRoot_simpleRoot cs i, ?_⟩
      show Nonpos _
      rw [rho_mul, rho_simple_simpleRoot, map_neg]
      exact (nonneg_rho_simpleRoot cs h).neg
    · have hδ' : IsInversion cs w δ := hδ
      have hne : δ ≠ simpleRoot i := by
        rintro rfl
        exact h (isRightDescent_iff_nonpos.mpr hδ'.2)
      refine ⟨hδ'.1.refl_simpleRoot hne, ?_⟩
      show Nonpos _
      rw [rho_mul, rho_simple, hss]
      exact hδ'.2

/-- `|N(w)| = ℓ(w)`. -/
theorem ncard_setOf_isInversion : ∀ (n : ℕ) (w : W), cs.length w = n →
    {γ : B →₀ ℝ | IsInversion cs w γ}.ncard = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw
  by_cases h1 : w = 1
  · subst h1
    have h0 : {γ : B →₀ ℝ | IsInversion cs 1 γ} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro γ ⟨h1, h2⟩
      rw [rho_one] at h2
      exact h1.1.not_nonpos_of_nonneg h1.2 h2
    rw [h0, Set.ncard_empty, ← hw, cs.length_one]
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
  have hlen := cs.isRightDescent_iff.mp hi
  have hnd : ¬cs.IsRightDescent (w * cs.simple i) i :=
    cs.isRightDescent_iff_not_isRightDescent_mul.mp hi
  have hset := setOf_isInversion_mul_simple cs hnd
  rw [cs.simple_mul_simple_cancel_right] at hset
  have hnotmem : simpleRoot i ∉
      refl M (simpleRoot i) '' {γ : B →₀ ℝ | IsInversion cs (w * cs.simple i) γ} := by
    rintro ⟨δ, hδ, hδi⟩
    have hδ' : IsInversion cs (w * cs.simple i) δ := hδ
    have h2 : δ = -simpleRoot i := by
      rw [← refl_refl (bil_simpleRoot_self M i) δ, hδi, refl_self (bil_simpleRoot_self M i)]
    have h3 := hδ'.1.2 i
    rw [h2] at h3
    simp at h3
    linarith
  have hfin : (refl M (simpleRoot i) ''
      {γ : B →₀ ℝ | IsInversion cs (w * cs.simple i) γ}).Finite :=
    (finite_setOf_isInversion cs _).image _
  rw [hset, Set.ncard_insert_of_notMem hnotmem hfin,
    Set.ncard_image_of_injective _ (refl_simpleRoot_injective i),
    ih (cs.length (w * cs.simple i)) (by omega) _ rfl]
  omega

/-- **Lemma 2.2(1)**, in terms of roots: the number of positive roots `α` such that `H_α`
separates `xC` and `yC` is `ℓ(y⁻¹ x)`. -/
theorem ncard_separating_roots (x y : W) :
    {α : B →₀ ℝ | IsPosRoot cs α ∧ Separates α (chamber cs x) (chamber cs y)}.ncard =
      cs.length (y⁻¹ * x) := by
  classical
  -- the positive root among `± x γ`
  let ψ : (B →₀ ℝ) → (B →₀ ℝ) := fun γ =>
    if Nonneg (rho cs x γ) then rho cs x γ else -rho cs x γ
  have hψ : {α : B →₀ ℝ | IsPosRoot cs α ∧ Separates α (chamber cs x) (chamber cs y)} =
      ψ '' {γ : B →₀ ℝ | IsInversion cs (y⁻¹ * x) γ} := by
    ext α
    constructor
    · rintro ⟨hα, hsep⟩
      rw [separates_chamber_iff cs hα.1] at hsep
      rcases hsep with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine ⟨rho cs x⁻¹ α, ⟨⟨hα.1.map_rho _, hx⟩, ?_⟩, ?_⟩
        · show Nonpos _
          rw [rho_mul, rho_rho_inv]
          exact hy
        · show ψ (rho cs x⁻¹ α) = α
          simp only [ψ, rho_rho_inv]
          exact ite_eq_left hα.nonneg
      · refine ⟨-rho cs x⁻¹ α, ⟨⟨(hα.1.map_rho _).neg, hx.neg⟩, ?_⟩, ?_⟩
        · show Nonpos _
          rw [map_neg, rho_mul, rho_rho_inv]
          exact hy.neg
        · show ψ (-rho cs x⁻¹ α) = α
          simp only [ψ, map_neg, rho_rho_inv, neg_neg]
          exact ite_eq_right (hα.1.neg.not_nonneg_of_nonpos hα.nonneg.neg)
    · rintro ⟨γ, ⟨hγ, hγ2⟩, rfl⟩
      have hγ2' : Nonpos (rho cs y⁻¹ (rho cs x γ)) := by
        have h2 : Nonpos (rho cs (y⁻¹ * x) γ) := hγ2
        rwa [rho_mul] at h2
      have hroot : IsRoot cs (rho cs x γ) := hγ.1.map_rho x
      by_cases hn : Nonneg (rho cs x γ)
      · have e : ψ γ = rho cs x γ := ite_eq_left hn
        rw [e]
        refine ⟨⟨hroot, hn⟩, (separates_chamber_iff cs hroot x y).mpr (Or.inl ⟨?_, hγ2'⟩)⟩
        rw [rho_inv_rho]
        exact hγ.2
      · have e : ψ γ = -rho cs x γ := ite_eq_right hn
        rw [e]
        refine ⟨⟨hroot.neg, (hroot.nonpos_of_not_nonneg hn).neg⟩,
          (separates_chamber_iff cs hroot.neg x y).mpr (Or.inr ⟨?_, ?_⟩)⟩
        · rw [map_neg, rho_inv_rho]
          exact hγ.nonneg.neg
        · rw [map_neg]
          exact hγ2'.neg
  have hinj : Set.InjOn ψ {γ : B →₀ ℝ | IsInversion cs (y⁻¹ * x) γ} := by
    rintro γ ⟨hγ, -⟩ δ ⟨hδ, -⟩ h
    have key : rho cs x γ = rho cs x δ ∨ rho cs x γ = -rho cs x δ := by
      simp only [ψ] at h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (by rw [← h, neg_neg])
      · exact Or.inl (neg_injective h)
    rcases key with h1 | h1
    · have := congrArg (rho cs x⁻¹) h1
      rwa [rho_inv_rho, rho_inv_rho] at this
    · exfalso
      have h2 := congrArg (rho cs x⁻¹) h1
      rw [map_neg, rho_inv_rho, rho_inv_rho] at h2
      exact hγ.1.not_nonpos_of_nonneg hγ.nonneg (by rw [h2]; exact hδ.nonneg.neg)
  rw [hψ, hinj.ncard_image]
  exact ncard_setOf_isInversion cs _ _ rfl

/-- **Lemma 2.2(1).** The distance between `xC` and `yC`, i.e. the number of hyperplanes in `𝔓`
separating them, is `ℓ(y⁻¹ x)`. -/
theorem ncard_separating_hyperplanes (x y : W) :
    {H : Set (Module.Dual ℝ (B →₀ ℝ)) | ∃ α, IsPosRoot cs α ∧ H = hyperplane α ∧
      Separates α (chamber cs x) (chamber cs y)}.ncard = cs.length (y⁻¹ * x) := by
  have h : {H : Set (Module.Dual ℝ (B →₀ ℝ)) | ∃ α, IsPosRoot cs α ∧ H = hyperplane α ∧
      Separates α (chamber cs x) (chamber cs y)} =
      hyperplane '' {α : B →₀ ℝ | IsPosRoot cs α ∧ Separates α (chamber cs x) (chamber cs y)} := by
    ext H
    constructor
    · rintro ⟨α, hα, rfl, hsep⟩
      exact ⟨α, ⟨hα, hsep⟩, rfl⟩
    · rintro ⟨α, ⟨hα, hsep⟩, rfl⟩
      exact ⟨α, hα, rfl, hsep⟩
  have hinj : Set.InjOn hyperplane
      {α : B →₀ ℝ | IsPosRoot cs α ∧ Separates α (chamber cs x) (chamber cs y)} := by
    rintro α ⟨hα, -⟩ β ⟨hβ, -⟩ hαβ
    exact eq_of_hyperplane_eq cs hα hβ hαβ
  rw [h, hinj.ncard_image, ncard_separating_roots]

/-- Only finitely many root hyperplanes separate two chambers. -/
theorem finite_separating_roots (x y : W) :
    {α : B →₀ ℝ | IsPosRoot cs α ∧ Separates α (chamber cs x) (chamber cs y)}.Finite := by
  refine (((finite_setOf_isInversion cs (y⁻¹ * x)).image (rho cs x)).union
    ((finite_setOf_isInversion cs (x⁻¹ * y)).image (rho cs y))).subset ?_
  rintro α ⟨hα, hsep⟩
  rw [separates_chamber_iff cs hα.1] at hsep
  rcases hsep with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    refine ⟨rho cs x⁻¹ α, ⟨⟨hα.1.map_rho _, hx⟩, ?_⟩, rho_rho_inv cs x α⟩
    show Nonpos _
    rw [rho_mul, rho_rho_inv]
    exact hy
  · right
    refine ⟨rho cs y⁻¹ α, ⟨⟨hα.1.map_rho _, hy⟩, ?_⟩, rho_rho_inv cs y α⟩
    show Nonpos _
    rw [rho_mul, rho_rho_inv]
    exact hx

/-- **Lemma 2.2(1)**, with the cardinality in `ℕ∞`: in particular the set of separating
hyperplanes is finite. -/
theorem encard_separating_hyperplanes (x y : W) :
    {H : Set (Module.Dual ℝ (B →₀ ℝ)) | ∃ α, IsPosRoot cs α ∧ H = hyperplane α ∧
      Separates α (chamber cs x) (chamber cs y)}.encard = cs.length (y⁻¹ * x) := by
  have hfin : {H : Set (Module.Dual ℝ (B →₀ ℝ)) | ∃ α, IsPosRoot cs α ∧ H = hyperplane α ∧
      Separates α (chamber cs x) (chamber cs y)}.Finite := by
    refine ((finite_separating_roots cs x y).image hyperplane).subset ?_
    rintro H ⟨α, hα, rfl, hsep⟩
    exact ⟨α, ⟨hα, hsep⟩, rfl⟩
  rw [← hfin.cast_ncard_eq, ncard_separating_hyperplanes]

/-! ### Remark 2.9 -/

/-- The image of a root hyperplane under `w ∈ W` is a root hyperplane. -/
theorem dualAct_image_mem_rootHyperplanes (w : W) {H : Set (Module.Dual ℝ (B →₀ ℝ))}
    (hH : H ∈ rootHyperplanes cs) : dualAct cs w '' H ∈ rootHyperplanes cs := by
  obtain ⟨α, hα, rfl⟩ := hH
  rw [dualAct_image_hyperplane]
  rcases (hα.1.map_rho w).nonneg_or_nonpos with h | h
  · exact ⟨_, ⟨hα.1.map_rho w, h⟩, rfl⟩
  · exact ⟨_, ⟨(hα.1.map_rho w).neg, h.neg⟩, (hyperplane_neg _).symm⟩

/-- **Remark 2.9(1).** A single root hyperplane is an intersecting set. -/
theorem isIntersecting_singleton [Finite B] {H : Set (Module.Dual ℝ (B →₀ ℝ))}
    (hH : H ∈ rootHyperplanes cs) : IsIntersecting cs {H} := by
  refine ⟨Set.singleton_subset_iff.mpr hH, ?_⟩
  rintro _ rfl _ rfl
  obtain ⟨α, hα, rfl⟩ := hH
  obtain ⟨f, hf1, hf2⟩ := hyperplane_inter_titsConeInterior_nonempty cs hα.1
  exact ⟨f, ⟨hf1, hf1⟩, hf2⟩

/-- **Remark 2.9(2).** If `𝔔` is intersecting, so is `w(𝔔) = {wP | P ∈ 𝔔}`. -/
theorem IsIntersecting.image_dualAct [Finite B] {𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ)))}
    (h : IsIntersecting cs 𝔔) (w : W) :
    IsIntersecting cs ((fun H => dualAct cs w '' H) '' 𝔔) := by
  constructor
  · rintro _ ⟨H, hH, rfl⟩
    exact dualAct_image_mem_rootHyperplanes cs w (h.1 hH)
  · rintro _ ⟨H₁, h₁, rfl⟩ _ ⟨H₂, h₂, rfl⟩
    obtain ⟨f, ⟨hf1, hf2⟩, hf3⟩ := h.2 H₁ h₁ H₂ h₂
    refine ⟨dualAct cs w f, ⟨Set.mem_image_of_mem _ hf1, Set.mem_image_of_mem _ hf2⟩, ?_⟩
    rw [mem_titsConeInterior_iff] at hf3 ⊢
    exact hf3.comp_rho w⁻¹

/-- Definition 2.8 in terms of Definition 2.7: `𝔔` is intersecting iff it consists of root
hyperplanes and intersects pairwise with itself. -/
theorem isIntersecting_iff_intersectPairwise {𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ)))} :
    IsIntersecting cs 𝔔 ↔ 𝔔 ⊆ rootHyperplanes cs ∧ IntersectPairwise cs 𝔔 𝔔 :=
  Iff.rfl

/-! ### Lemma 2.3 -/

/-- **Lemma 2.3.** Let `f ∈ U`. The stabilizer `Stab_W(f)` is finite if and only if `f ∈ U°`. -/
theorem finite_stabilizer_iff_mem_titsConeInterior [Finite B] {f : Module.Dual ℝ (B →₀ ℝ)}
    (hf : f ∈ titsCone cs) :
    {w : W | dualAct cs w f = f}.Finite ↔ f ∈ titsConeInterior cs := by
  classical
  rw [mem_titsConeInterior_iff]
  constructor
  · -- every positive root vanishing on `f` gives a reflection in the stabilizer
    intro hfin
    have hZ : {γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ = 0}.Finite := by
      let τ : (B →₀ ℝ) → W := fun γ =>
        if h : IsRoot cs γ then h.exists_rho_eq_refl.choose else 1
      have hτ : ∀ γ, IsRoot cs γ → rho cs (τ γ) = refl M γ := by
        intro γ h
        simp only [τ, h, ↓reduceDIte]
        exact h.exists_rho_eq_refl.choose_spec
      refine Set.Finite.of_finite_image (f := τ) (hfin.subset ?_) ?_
      · rintro _ ⟨γ, ⟨hγ, hγ0⟩, rfl⟩
        show dualAct cs (τ γ) f = f
        refine LinearMap.ext fun v => ?_
        have h1 : f v = f (rho cs (τ γ)⁻¹ v) := by
          conv_lhs => rw [← rho_rho_inv cs (τ γ) v, hτ γ hγ.1, refl_apply, map_sub, map_smul,
            hγ0, smul_zero, sub_zero]
        exact h1.symm
      · rintro γ ⟨hγ, -⟩ δ ⟨hδ, -⟩ h
        have h1 : refl M γ = refl M δ := by rw [← hτ γ hγ.1, ← hτ δ hδ.1, h]
        have h2 := congrArg (fun r : Module.End ℝ (B →₀ ℝ) => r γ) h1
        simp only [refl_self hγ.1.bil_self, refl_apply] at h2
        -- `γ = B(δ, γ) δ`
        have h3 : γ = bil M δ γ • δ := by
          have : (2 : ℝ) • γ = (2 * bil M δ γ) • δ := by
            have e : (2 : ℝ) • γ = γ - -γ := by module
            rw [e, h2]
            module
          have h4 := congrArg (fun v : B →₀ ℝ => (2 : ℝ)⁻¹ • v) this
          simp only [smul_smul] at h4
          have e1 : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
          have e2 : (2 : ℝ)⁻¹ * (2 * bil M δ γ) = bil M δ γ := by ring
          rwa [e1, one_smul, e2] at h4
        have h5 : bil M δ γ * bil M δ γ = 1 := by
          have h6 := hγ.1.bil_self
          rw [h3, map_smul, map_smul, LinearMap.smul_apply, hδ.1.bil_self] at h6
          simpa using h6
        have h7 : bil M δ γ = 1 ∨ bil M δ γ = -1 := by
          have h8 : (bil M δ γ - 1) * (bil M δ γ + 1) = 0 := by ring_nf; linarith
          rcases mul_eq_zero.mp h8 with h9 | h9
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        rcases h7 with h7 | h7
        · rw [h3, h7, one_smul]
        · exfalso
          rw [h7] at h3
          refine hγ.1.not_nonpos_of_nonneg hγ.nonneg fun i => ?_
          have h10 := hδ.nonneg i
          rw [h3]
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          linarith
    refine ((finite_neg_of_mem_titsCone cs hf).union hZ).subset ?_
    rintro γ ⟨hγ, hle⟩
    rcases lt_or_eq_of_le hle with h | h
    · exact Or.inl ⟨hγ, h⟩
    · exact Or.inr ⟨hγ, h⟩
  · -- move `f` into the closed chamber, where the stabilizer is finite
    intro hD
    obtain ⟨w₀, hw₀⟩ := exists_rho_nonneg_simpleRoot cs hD
    have hT := finite_stabilizer_of_inD cs (g := f.comp (rho cs w₀)) hw₀ (hD.comp_rho w₀)
    refine (hT.preimage (f := fun w : W => w₀⁻¹ * w⁻¹ * w₀) ?_).subset ?_
    · intro a _ b _ hab
      have h1 : w₀⁻¹ * a⁻¹ * w₀ = w₀⁻¹ * b⁻¹ * w₀ := hab
      have h2 : a⁻¹ = b⁻¹ := by
        have := congrArg (fun t => w₀ * t * w₀⁻¹) h1
        simpa [mul_assoc] using this
      exact inv_injective h2
    · intro w hw
      have hw' : dualAct cs w f = f := hw
      show (f.comp (rho cs w₀)).comp (rho cs (w₀⁻¹ * w⁻¹ * w₀)) = f.comp (rho cs w₀)
      refine LinearMap.ext fun v => ?_
      have h1 : (dualAct cs w f) (rho cs w₀ v) = f (rho cs w₀ v) := by rw [hw']
      simp only [dualAct, LinearMap.comp_apply] at h1 ⊢
      rw [rho_mul, rho_mul, rho_rho_inv]
      exact h1

end LusztigBound
