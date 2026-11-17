/-
Theorem 1.4 of the paper in the root-theoretic form of Appendix B (Theorem B.1): every deletion
path with `p` stays yields a 2-spherical set of `p` positive roots.

The proof follows Appendix B. A deletion path is read letter by letter; we keep a 2-spherical
set `Q ⊆ N(y) ∩ N(z)`, where `y` is the product of the letters read so far and `z` is the
current element of the path.

* A *move* (`z ↦ z s`) replaces `Q` by `s Q` (case (I) of the paper).
* A *stay* (allowed when `z s < z`) replaces `Q` by `A ∪ s (Q ∖ A) ∪ {α_s}` (case (II)), where
  `A ⊆ Q` is the smallest subset containing `A₀ = {α ∈ Q | s α ∉ N(z)}` and such that
  `γ ∈ A` whenever `γ ∈ Q` and `|B(s γ, β)| ≥ 1` for some `β ∈ A`. This is the union of the
  sets `𝒜₀, 𝒜₁, …` of the paper; instead of the induction on the layer index used there, we
  prove an invariant of the closure (`StayInv`) directly.
-/
import LusztigBound.Roots.Dominance
import LusztigBound.Reduction.Path

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-! ### Preliminaries -/

theorem bil_refl_right (γ v w : B →₀ ℝ) :
    bil M v (refl M γ w) = bil M v w - 2 * bil M γ v * bil M γ w := by
  rw [bil_comm, bil_refl_left, bil_comm M w v]
  ring

theorem rho_mul_simple (w : W) (i : B) (v : B →₀ ℝ) :
    rho cs (w * cs.simple i) v = rho cs w (refl M (simpleRoot i) v) := by
  rw [rho_mul, rho_simple]

theorem rho_refl_simpleRoot (w : W) (i : B) (v : B →₀ ℝ) :
    rho cs w (refl M (simpleRoot i) v) =
      rho cs w v - (2 * bil M (simpleRoot i) v) • rho cs w (simpleRoot i) := by
  rw [refl_apply, map_sub, map_smul]

/-- If `w γ ≤ 0`, `w α_i ≥ 0` and `B(α_i, γ) ≥ 0`, then `w s_i γ ≤ 0`. -/
theorem nonpos_rho_refl_of_bil_nonneg {w : W} {i : B} {γ : B →₀ ℝ} (hγ : Nonpos (rho cs w γ))
    (ha : Nonneg (rho cs w (simpleRoot i))) (hb : 0 ≤ bil M (simpleRoot i) γ) :
    Nonpos (rho cs w (refl M (simpleRoot i) γ)) := by
  rw [rho_refl_simpleRoot]
  intro j
  have h1 := hγ j
  have h2 := ha j
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg hb h2]

/-- If `w γ ≤ 0`, `w α_i ≤ 0` and `B(α_i, γ) ≤ 0`, then `w s_i γ ≤ 0`. -/
theorem nonpos_rho_refl_of_bil_nonpos {w : W} {i : B} {γ : B →₀ ℝ} (hγ : Nonpos (rho cs w γ))
    (ha : Nonpos (rho cs w (simpleRoot i))) (hb : bil M (simpleRoot i) γ ≤ 0) :
    Nonpos (rho cs w (refl M (simpleRoot i) γ)) := by
  rw [rho_refl_simpleRoot]
  intro j
  have h1 := hγ j
  have h2 := ha j
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hb h2]

theorem refl_simpleRoot_injective (i : B) :
    Function.Injective (refl M (simpleRoot i) : (B →₀ ℝ) → (B →₀ ℝ)) :=
  Function.LeftInverse.injective (refl_refl (bil_simpleRoot_self M i))

/-- If `y s_i > y`, no element of `N(y)` equals `α_i`. -/
theorem ne_simpleRoot_of_isInversion {y : W} {i : B} {γ : B →₀ ℝ}
    (hy : ¬cs.IsRightDescent y i) (h : IsInversion cs y γ) : γ ≠ simpleRoot i := by
  rintro rfl
  exact hy (isRightDescent_iff_nonpos.mpr h.2)

theorem isPosRoot_refl_of_isInversion {y : W} {i : B} {γ : B →₀ ℝ}
    (hy : ¬cs.IsRightDescent y i) (h : IsInversion cs y γ) :
    IsPosRoot cs (refl M (simpleRoot i) γ) :=
  h.1.refl_simpleRoot (ne_simpleRoot_of_isInversion hy h)

/-- If `y s_i > y` and `z s_i < z`, then `|B(α_i, γ)| < 1` for all `γ ∈ N(y) ∩ N(z)`
(paper, proof of (i) in Appendix B). -/
theorem abs_bil_simpleRoot_lt_one {y z : W} {i : B} {γ : B →₀ ℝ}
    (hy : ¬cs.IsRightDescent y i) (hz : cs.IsRightDescent z i)
    (h1 : IsInversion cs y γ) (h2 : IsInversion cs z γ) : |bil M (simpleRoot i) γ| < 1 := by
  rw [abs_lt]
  constructor
  · exact neg_one_lt_bil_of_isInversion (isInversion_simpleRoot_iff.mpr hz) h2
  · by_contra hge
    rcases dom_or_dom_of_one_le_bil (isRoot_simpleRoot cs i) h1.1.1 (not_lt.mp hge) with hd | hd
    · -- `α_i` dominates `γ`: apply `s_i`
      have h3 := hd (cs.simple i) (by
        rw [rho_simple_simpleRoot]
        exact (nonneg_simpleRoot i).neg)
      rw [rho_simple] at h3
      have h4 := isPosRoot_refl_of_isInversion hy h1
      exact h4.1.not_nonpos_of_nonneg h4.2 h3
    · -- `γ` dominates `α_i`: apply `y`
      exact ((isRoot_simpleRoot cs i).map_rho y).not_nonpos_of_nonneg
        (nonneg_rho_simpleRoot cs hy) (hd y h1.2)

/-! ### Case (I): a move -/

theorem exists_twoSpherical_move {y z : W} {i : B} {Q : Finset (B →₀ ℝ)}
    (hy : ¬cs.IsRightDescent y i) (hQ : TwoSpherical cs Q)
    (hinv : ∀ γ ∈ Q, IsInversion cs y γ ∧ IsInversion cs z γ) :
    ∃ Q' : Finset (B →₀ ℝ), TwoSpherical cs Q' ∧ Q'.card = Q.card ∧
      ∀ γ ∈ Q', IsInversion cs (y * cs.simple i) γ ∧ IsInversion cs (z * cs.simple i) γ := by
  classical
  refine ⟨Q.image (refl M (simpleRoot i)), ⟨?_, ?_⟩,
    Finset.card_image_of_injective _ (refl_simpleRoot_injective i), ?_⟩
  · intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hγ
    exact isPosRoot_refl_of_isInversion hy (hinv γ' hγ').1
  · intro γ hγ δ hδ hne
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨δ', hδ', rfl⟩ := Finset.mem_image.mp hδ
    rw [bil_refl_refl (bil_simpleRoot_self M i)]
    exact hQ.2 γ' hγ' δ' hδ' (fun h => hne (by rw [h]))
  · intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp hγ
    have hpos := isPosRoot_refl_of_isInversion hy (hinv γ' hγ').1
    refine ⟨⟨hpos, ?_⟩, ⟨hpos, ?_⟩⟩
    · show Nonpos _
      rw [rho_mul_simple, refl_refl (bil_simpleRoot_self M i)]
      exact (hinv γ' hγ').1.2
    · show Nonpos _
      rw [rho_mul_simple, refl_refl (bil_simpleRoot_self M i)]
      exact (hinv γ' hγ').2.2

/-! ### Case (II): a stay -/

/-- The subset `𝒜 = 𝒜₀ ⊔ 𝒜₁ ⊔ ⋯` of `Q` (paper, Appendix B), as a closure: it contains every
`α ∈ Q` with `s_i α ∉ N(z)`, and with `β` every `γ ∈ Q` such that `|B(s_i γ, β)| ≥ 1`. -/
inductive Reach (cs : CoxeterSystem M W) (Q : Finset (B →₀ ℝ)) (z : W) (i : B) :
    (B →₀ ℝ) → Prop
  | base {α : B →₀ ℝ} : α ∈ Q → ¬Nonpos (rho cs (z * cs.simple i) α) → Reach cs Q z i α
  | step {β γ : B →₀ ℝ} : Reach cs Q z i β → γ ∈ Q →
      1 ≤ |bil M (refl M (simpleRoot i) γ) β| → Reach cs Q z i γ

theorem Reach.mem {Q : Finset (B →₀ ℝ)} {z : W} {i : B} {δ : B →₀ ℝ}
    (h : Reach cs Q z i δ) : δ ∈ Q := by
  cases h with
  | base h _ => exact h
  | step _ h _ => exact h

/-- The invariant satisfied by the elements of `𝒜`: either `B(α_i, δ) > 0` and (`s_i δ ∉ N(z)`
or `δ` dominates `s_i β'` for some `β' ∈ Q`), or `B(α_i, δ) < 0` and `s_i γ₀` dominates `δ`
for some `γ₀ ∈ Q`. (In the paper these are the elements of `𝒜_k` with `k` even, resp. odd.) -/
def StayInv (cs : CoxeterSystem M W) (Q : Finset (B →₀ ℝ)) (z : W) (i : B) (δ : B →₀ ℝ) :
    Prop :=
  (0 < bil M (simpleRoot i) δ ∧ (¬Nonpos (rho cs (z * cs.simple i) δ) ∨
      ∃ β' ∈ Q, Dom cs δ (refl M (simpleRoot i) β'))) ∨
    (bil M (simpleRoot i) δ < 0 ∧ ∃ γ₀ ∈ Q, Dom cs (refl M (simpleRoot i) γ₀) δ)

/-- An element of `Q` satisfying the invariant lies in `N(y s_i)`. -/
theorem StayInv.nonpos {y z : W} {i : B} {Q : Finset (B →₀ ℝ)} {δ : B →₀ ℝ}
    (hy : ¬cs.IsRightDescent y i) (hinv : ∀ γ ∈ Q, IsInversion cs y γ ∧ IsInversion cs z γ)
    (hδ : δ ∈ Q) (h : StayInv cs Q z i δ) : Nonpos (rho cs (y * cs.simple i) δ) := by
  rw [rho_mul_simple]
  rcases h with ⟨hpos, -⟩ | ⟨-, γ₀, hγ₀, hdom⟩
  · exact nonpos_rho_refl_of_bil_nonneg (hinv δ hδ).1.2 (nonneg_rho_simpleRoot cs hy) hpos.le
  · have h1 := hdom.map_refl_simpleRoot i
    rw [refl_refl (bil_simpleRoot_self M i)] at h1
    exact h1 y (hinv γ₀ hγ₀).1.2

/-- Every element of `𝒜` satisfies the invariant (paper, Appendix B, Steps 2 and 3). -/
theorem Reach.stayInv {y z : W} {i : B} {Q : Finset (B →₀ ℝ)} {δ : B →₀ ℝ}
    (hy : ¬cs.IsRightDescent y i) (hz : cs.IsRightDescent z i) (hQ : TwoSpherical cs Q)
    (hinv : ∀ γ ∈ Q, IsInversion cs y γ ∧ IsInversion cs z γ) (h : Reach cs Q z i δ) :
    StayInv cs Q z i δ := by
  induction h with
  | @base α hα hnp =>
    refine Or.inl ⟨?_, Or.inl hnp⟩
    by_contra hle
    rw [rho_mul_simple] at hnp
    exact hnp (nonpos_rho_refl_of_bil_nonpos (hinv α hα).2.2 (nonpos_rho_simpleRoot cs hz)
      (not_lt.mp hle))
  | @step β γ hβ hγ habs ih =>
    by_cases hγβ : γ = β
    · rw [hγβ]
      exact ih
    have hβQ := hβ.mem
    have hss : ∀ v : B →₀ ℝ, refl M (simpleRoot i) (refl M (simpleRoot i) v) = v :=
      refl_refl (bil_simpleRoot_self M i)
    -- `s β ∈ N(y)`
    have hsβ_inv : IsInversion cs y (refl M (simpleRoot i) β) := by
      refine ⟨isPosRoot_refl_of_isInversion hy (hinv β hβQ).1, ?_⟩
      have h1 := ih.nonpos hy hinv hβQ
      rwa [rho_mul_simple] at h1
    have hgt : -1 < bil M (refl M (simpleRoot i) β) γ :=
      neg_one_lt_bil_of_isInversion hsβ_inv (hinv γ hγ).1
    have hexp : bil M (refl M (simpleRoot i) β) γ =
        bil M β γ - 2 * bil M (simpleRoot i) β * bil M (simpleRoot i) γ := bil_refl_left _ _ _
    have hcomm : bil M (refl M (simpleRoot i) γ) β = bil M (refl M (simpleRoot i) β) γ := by
      rw [bil_refl_left, bil_refl_left, bil_comm M γ β]
      ring
    rw [hcomm] at habs
    have hge : 1 ≤ bil M (refl M (simpleRoot i) β) γ := by
      rcases le_abs.mp habs with h | h
      · exact h
      · linarith
    have hlt : bil M β γ < 1 := (abs_lt.mp (hQ.2 β hβQ γ hγ (Ne.symm hγβ))).2
    have hprod : bil M (simpleRoot i) β * bil M (simpleRoot i) γ < 0 := by nlinarith
    have hdom := dom_or_dom_of_one_le_bil hsβ_inv.1.1 (hinv γ hγ).1.1.1 hge
    rcases ih with ⟨hβpos, hβ2⟩ | ⟨hβneg, γ₀, hγ₀, hdomγ₀⟩
    · -- `B(α_i, β) > 0`, hence `B(α_i, γ) < 0`; we show that `s β` dominates `γ`
      have hγneg : bil M (simpleRoot i) γ < 0 := by nlinarith
      refine Or.inr ⟨hγneg, β, hβQ, ?_⟩
      rcases hdom with hd | hd
      · exact hd
      · rcases hβ2 with hnp | ⟨β', hβ', hdβ'⟩
        · exfalso
          apply hnp
          rw [rho_mul_simple]
          exact hd z (hinv γ hγ).2.2
        · have h1 : Dom cs (refl M (simpleRoot i) γ) β := by
            have := hd.map_refl_simpleRoot i
            rwa [hss] at this
          have h2 : Dom cs γ β' := by
            have := (h1.trans hdβ').map_refl_simpleRoot i
            rwa [hss, hss] at this
          by_cases hγβ' : γ = β'
          · have := hdβ'.map_refl_simpleRoot i
            rwa [← hγβ', hss] at this
          · exfalso
            exact not_dom_of_bil_lt_one (hinv γ hγ).1.1.1 (hinv β' hβ').1.1
              (abs_lt.mp (hQ.2 γ hγ β' hβ' hγβ')).2 h2
    · -- `B(α_i, β) < 0`, hence `B(α_i, γ) > 0`; we show that `γ` dominates `s β`
      have hγpos : 0 < bil M (simpleRoot i) γ := by nlinarith
      refine Or.inl ⟨hγpos, Or.inr ⟨β, hβQ, ?_⟩⟩
      rcases hdom with hd | hd
      · have h1 : Dom cs γ₀ (refl M (simpleRoot i) β) := by
          have := hdomγ₀.map_refl_simpleRoot i
          rwa [hss] at this
        have h2 : Dom cs γ₀ γ := h1.trans hd
        by_cases hγ₀γ : γ₀ = γ
        · have := hdomγ₀.map_refl_simpleRoot i
          rwa [hγ₀γ, hss] at this
        · exfalso
          exact not_dom_of_bil_lt_one (hinv γ₀ hγ₀).1.1.1 (hinv γ hγ).1.1
            (abs_lt.mp (hQ.2 γ₀ hγ₀ γ hγ hγ₀γ)).2 h2
      · exact hd

theorem exists_twoSpherical_stay {y z : W} {i : B} {Q : Finset (B →₀ ℝ)}
    (hy : ¬cs.IsRightDescent y i) (hz : cs.IsRightDescent z i) (hQ : TwoSpherical cs Q)
    (hinv : ∀ γ ∈ Q, IsInversion cs y γ ∧ IsInversion cs z γ) :
    ∃ Q' : Finset (B →₀ ℝ), TwoSpherical cs Q' ∧ Q'.card = Q.card + 1 ∧
      ∀ γ ∈ Q', IsInversion cs (y * cs.simple i) γ ∧ IsInversion cs z γ := by
  classical
  set a : B →₀ ℝ := simpleRoot i with ha
  have hss : ∀ v : B →₀ ℝ, refl M a (refl M a v) = v := refl_refl (bil_simpleRoot_self M i)
  set A : Finset (B →₀ ℝ) := Q.filter (fun δ => Reach cs Q z i δ) with hA
  set C : Finset (B →₀ ℝ) := Q.filter (fun δ => ¬Reach cs Q z i δ) with hC
  have hAQ : ∀ {δ}, δ ∈ A → δ ∈ Q ∧ Reach cs Q z i δ := fun h => Finset.mem_filter.mp h
  have hCQ : ∀ {δ}, δ ∈ C → δ ∈ Q ∧ ¬Reach cs Q z i δ := fun h => Finset.mem_filter.mp h
  -- basic facts about the elements of `Q`
  have hpos : ∀ γ ∈ Q, IsPosRoot cs (refl M a γ) := fun γ hγ =>
    isPosRoot_refl_of_isInversion hy (hinv γ hγ).1
  have habs : ∀ γ ∈ Q, |bil M a γ| < 1 := fun γ hγ =>
    abs_bil_simpleRoot_lt_one hy hz (hinv γ hγ).1 (hinv γ hγ).2
  have haQ : a ∉ Q := fun h => ne_simpleRoot_of_isInversion hy (hinv a h).1 rfl
  have haC : a ∉ C.image (refl M a) := by
    intro h
    obtain ⟨β, hβ, hβa⟩ := Finset.mem_image.mp h
    have h1 : β = -a := by
      rw [← hss β, hβa, refl_self (bil_simpleRoot_self M i)]
    have h2 := (hinv β (hCQ hβ).1).1.1.2 i
    rw [h1] at h2
    simp [ha] at h2
    linarith
  -- `A` and `s C` are disjoint
  have hdisj : Disjoint A (C.image (refl M a)) := by
    rw [Finset.disjoint_left]
    intro α hα hα'
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα'
    refine (hCQ hβ).2 (Reach.step (hAQ hα).2 (hCQ hβ).1 ?_)
    rw [(hpos β (hCQ hβ).1).1.bil_self]
    simp
  -- pairs `α ∈ A`, `s β ∈ s C`
  have hAC : ∀ α ∈ A, ∀ β ∈ C, |bil M α (refl M a β)| < 1 := by
    intro α hα β hβ
    by_contra hge
    refine (hCQ hβ).2 (Reach.step (hAQ hα).2 (hCQ hβ).1 ?_)
    rw [bil_comm]
    exact not_lt.mp hge
  -- pairs `α_i`, `s β`
  have haS : ∀ β ∈ Q, |bil M a (refl M a β)| < 1 := by
    intro β hβ
    have h1 : bil M a (refl M a β) = -bil M a β := by
      rw [bil_refl_right, bil_simpleRoot_self]
      ring
    rw [h1, abs_neg]
    exact habs β hβ
  refine ⟨insert a (A ∪ C.image (refl M a)), ⟨?_, ?_⟩, ?_, ?_⟩
  · -- all elements are positive roots
    intro γ hγ
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · exact isPosRoot_simpleRoot cs i
    rcases Finset.mem_union.mp hγ with hγ | hγ
    · exact (hinv γ (hAQ hγ).1).1.1
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
      exact hpos β (hCQ hβ).1
  · -- pairwise `|B| < 1`
    intro γ hγ δ hδ hne
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · rcases Finset.mem_insert.mp hδ with rfl | hδ
      · exact absurd rfl hne
      rcases Finset.mem_union.mp hδ with hδ | hδ
      · exact habs δ (hAQ hδ).1
      · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hδ
        exact haS β (hCQ hβ).1
    rcases Finset.mem_insert.mp hδ with rfl | hδ
    · rw [bil_comm]
      rcases Finset.mem_union.mp hγ with hγ | hγ
      · exact habs γ (hAQ hγ).1
      · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
        exact haS β (hCQ hβ).1
    rcases Finset.mem_union.mp hγ with hγ | hγ
    · rcases Finset.mem_union.mp hδ with hδ | hδ
      · exact hQ.2 γ (hAQ hγ).1 δ (hAQ hδ).1 hne
      · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hδ
        exact hAC γ hγ β hβ
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
      rcases Finset.mem_union.mp hδ with hδ | hδ
      · rw [bil_comm]
        exact hAC δ hδ β hβ
      · obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.mp hδ
        rw [bil_refl_refl (bil_simpleRoot_self M i)]
        exact hQ.2 β (hCQ hβ).1 β' (hCQ hβ').1 (fun h => hne (by rw [h]))
  · -- cardinality
    rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (refl_simpleRoot_injective i), hA, hC,
      Finset.card_filter_add_card_filter_not]
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact haQ (hAQ h).1
    · exact haC h
  · -- inversion sets
    intro γ hγ
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · refine ⟨⟨isPosRoot_simpleRoot cs i, ?_⟩, isInversion_simpleRoot_iff.mpr hz⟩
      show Nonpos _
      rw [rho_mul, rho_simple_simpleRoot, map_neg]
      exact (nonneg_rho_simpleRoot cs hy).neg
    rcases Finset.mem_union.mp hγ with hγ | hγ
    · refine ⟨⟨(hinv γ (hAQ hγ).1).1.1, ?_⟩, (hinv γ (hAQ hγ).1).2⟩
      exact ((hAQ hγ).2.stayInv hy hz hQ hinv).nonpos hy hinv (hAQ hγ).1
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
      refine ⟨⟨hpos β (hCQ hβ).1, ?_⟩, ⟨hpos β (hCQ hβ).1, ?_⟩⟩
      · show Nonpos _
        rw [rho_mul_simple, hss]
        exact (hinv β (hCQ hβ).1).1.2
      · show Nonpos _
        by_contra hnp
        refine (hCQ hβ).2 (Reach.base (hCQ hβ).1 ?_)
        rwa [rho_mul_simple]

/-! ### Theorem B.1 -/

theorem exists_twoSpherical_of_path_aux : ∀ (ω : List B) (y z z' : W) (p : ℕ)
    (Q : Finset (B →₀ ℝ)), cs.length (y * cs.wordProd ω) = cs.length y + ω.length →
    TwoSpherical cs Q → (∀ γ ∈ Q, IsInversion cs y γ ∧ IsInversion cs z γ) →
    Path cs z ω p z' →
    ∃ Q' : Finset (B →₀ ℝ), TwoSpherical cs Q' ∧ Q'.card = Q.card + p ∧
      ∀ γ ∈ Q', IsInversion cs (y * cs.wordProd ω) γ ∧ IsInversion cs z' γ := by
  intro ω
  induction ω with
  | nil =>
    intro y z z' p Q _ hQ hinv hpath
    obtain ⟨rfl, rfl⟩ := Path.nil_iff.mp hpath
    exact ⟨Q, hQ, rfl, by simpa using hinv⟩
  | cons i ω ih =>
    intro y z z' p Q hlen hQ hinv hpath
    -- `y s_i > y` and the rest of the word is still length-additive
    have h1 := cs.length_mul_le (y * cs.simple i) (cs.wordProd ω)
    have h2 := cs.length_wordProd_le ω
    have h3 := cs.length_mul_le y (cs.simple i)
    rw [cs.length_simple] at h3
    have hmul : y * cs.wordProd (i :: ω) = y * cs.simple i * cs.wordProd ω := by
      rw [cs.wordProd_cons, mul_assoc]
    rw [hmul, List.length_cons] at hlen
    have hy : ¬cs.IsRightDescent y i := by
      rw [cs.not_isRightDescent_iff]
      omega
    have hlen' : cs.length (y * cs.simple i * cs.wordProd ω) =
        cs.length (y * cs.simple i) + ω.length := by omega
    rcases Path.cons_iff.mp hpath with hmove | ⟨q, rfl, hz, hstay⟩
    · obtain ⟨Q₁, hQ₁, hcard₁, hinv₁⟩ := exists_twoSpherical_move (z := z) hy hQ hinv
      obtain ⟨Q', hQ', hcard', hinv'⟩ := ih _ _ z' p Q₁ hlen' hQ₁ hinv₁ hmove
      exact ⟨Q', hQ', by rw [hcard', hcard₁], by rwa [hmul]⟩
    · obtain ⟨Q₁, hQ₁, hcard₁, hinv₁⟩ := exists_twoSpherical_stay hy hz hQ hinv
      obtain ⟨Q', hQ', hcard', hinv'⟩ := ih _ _ z' q Q₁ hlen' hQ₁ hinv₁ hstay
      exact ⟨Q', hQ', by rw [hcard', hcard₁]; ring, by rwa [hmul]⟩

variable (cs) in
/-- **Theorem B.1** (root-theoretic form of Theorem 1.4). If there is a deletion path from `x`
to `z` along a reduced word `ω` of `y` with `p` stays, then there is a 2-spherical set
`Q ⊆ N(y) ∩ N(z)` with `|Q| = p`. -/
theorem exists_twoSpherical_of_path {x z : W} {ω : List B} {p : ℕ} (hω : cs.IsReduced ω)
    (h : Path cs x ω p z) :
    ∃ Q : Finset (B →₀ ℝ), TwoSpherical cs Q ∧ Q.card = p ∧
      ∀ γ ∈ Q, IsInversion cs (cs.wordProd ω) γ ∧ IsInversion cs z γ := by
  obtain ⟨Q, hQ, hcard, hinv⟩ := exists_twoSpherical_of_path_aux ω 1 x z p ∅
    (by rw [one_mul, cs.length_one, zero_add]; exact hω)
    ⟨fun γ hγ => absurd hγ (Finset.notMem_empty γ), fun γ hγ => absurd hγ (Finset.notMem_empty γ)⟩
    (fun γ hγ => absurd hγ (Finset.notMem_empty γ)) h
  refine ⟨Q, hQ, by simpa using hcard, ?_⟩
  simpa using hinv

end LusztigBound
