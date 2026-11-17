/-
Theorem 3.1 of the paper: for a deletion sequence `I = {i_1 < ⋯ < i_p}` and every `n` there is a
set `𝔔_n` of root hyperplanes with the properties C(n), I(n), H(n), S(n), U(n). The proof is the
induction of §3.1, with the inductive step proved in `Geometry/InductionStep.lean`.

As a consequence one gets a second proof of Theorem 1.4, the one given in the main text of the
paper (the first one, in `Geometry/Intersecting.lean`, goes through Appendix B).
-/
import LusztigBound.Geometry.InductionStep

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The properties C(n), I(n), H(n), S(n), U(n) of Theorem 3.1 for the deletion position `i`
(the `n`-th element of `I`, where `n` is the number of elements of `I` that are `≤ i`) and the
first deletion position `i₁`, with the separation conditions expressed through the points
`pt cs w ∈ wC`. -/
def Stage (x : W) (ω : List B) (I : Finset ℕ) (i₁ i : ℕ)
    (𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) : Prop :=
  𝔔.encard = (I.filter (· ≤ i)).card ∧ IsIntersecting cs 𝔔 ∧
    hyperplane (wallRoot cs x ω i) ∈ 𝔔 ∧
    (∀ γ, IsRoot cs γ → hyperplane γ ∈ 𝔔 →
      pt cs (pathElt cs x ω i₁) γ * pt cs (pathElt cs x ω (i + 1)) γ < 0) ∧
    (∀ γ, IsRoot cs γ → hyperplane γ ∈ 𝔔 →
      0 < pt cs (pathElt cs x ω i₁) γ * pt cs (reflProd cs x ω I (i + 1)) γ)

/-- **Theorem 3.1**, with the separation conditions expressed through points of the chambers. -/
theorem exists_stage [Finite B] {x : W} {ω : List B} (hω : cs.IsReduced ω) {I : Finset ℕ}
    (hI : IsDeletionSequence cs x ω I) {i₁ : ℕ} (hmin : ∀ j ∈ I, i₁ ≤ j) :
    ∀ i ∈ I, ∃ 𝔔, Stage cs x ω I i₁ i 𝔔 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hil : i < ω.length := hI.lt_length hi
    have hroot := isRoot_wallRoot cs x ω hil
    have hi₁ : i₁ ≤ i := hmin i hi
    have pa : 0 < pt cs (pathElt cs x ω i₁) (wallRoot cs x ω i) :=
      pt_pathElt_wallRoot_pos cs hω hi₁ hil
    by_cases hfirst : ∃ j ∈ I, j < i
    · -- `n ≥ 2`: the inductive step of §3.1
      obtain ⟨j₀, hj₀I, hj₀⟩ := hfirst
      have hJ : (I.filter (· < i)).Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀I, hj₀⟩⟩
      obtain ⟨hi'I, hi'lt⟩ := Finset.mem_filter.mp ((I.filter (· < i)).max'_mem hJ)
      have hmax : ∀ j ∈ I, j < i → j ≤ (I.filter (· < i)).max' hJ := fun j hjI hj =>
        Finset.le_max' _ j (Finset.mem_filter.mpr ⟨hjI, hj⟩)
      generalize (I.filter (· < i)).max' hJ = i' at hi'I hi'lt hmax
      obtain ⟨𝔔', hC, hInt, -, hS, hU⟩ := ih i' hi'lt hi'I
      have hi'l : i' + 1 ≤ ω.length := by omega
      have st : Step cs (pathElt cs x ω i₁) (pathElt cs x ω i) (reflProd cs x ω I i)
          (wallRefl cs x ω i) (wallRoot cs x ω i) 𝔔' :=
        { isRoot := hroot
          rho_t := rho_wallRefl cs x ω hil
          same := mul_pos pa (pt_pathElt_wallRoot_pos cs hω (le_refl i) hil)
          sep := mul_neg_of_pos_of_neg pa (pt_reflProd_wallRoot_neg cs hI hi)
          unique := by
            intro γ hγ hlt
            rw [wallRefl_mul_pathElt cs x ω hil, pathElt_succ cs x ω hil,
              ← separates_chamber_iff_pt cs hγ, separates_chamber_mul_simple_iff cs hγ] at hlt
            rw [wallRoot_eq cs x ω hil]
            rcases hlt with rfl | rfl
            · rfl
            · exact hyperplane_neg _
          inter := hInt
          S := fun γ hγ hmem =>
            pt_mul_neg_of_le cs hω hγ (hmin i' hi'I |>.trans (Nat.le_succ i')) hi'lt hil.le
              (hS γ hγ hmem)
          U := by
            intro γ hγ hmem
            have h1 := hU γ hγ hmem
            rwa [← reflProd_eq_of_forall_notMem cs x ω i hi'lt
              (fun j hj1 hj2 hjI => absurd (hmax j hjI hj2) (by omega))] at h1 }
      obtain ⟨𝔔, h1, h2, h3, h4, h5⟩ := st.exists_next
      refine ⟨𝔔, ?_, h1, h3, ?_, ?_⟩
      · have hcard : (I.filter (· ≤ i)).card = (I.filter (· ≤ i')).card + 1 := by
          have e : I.filter (· ≤ i) = insert i (I.filter (· ≤ i')) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hjI, hj⟩
              rcases eq_or_lt_of_le hj with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨hjI, hmax j hjI hlt⟩
            · rintro (rfl | ⟨hjI, hj⟩)
              · exact ⟨hi, le_refl _⟩
              · exact ⟨hjI, by omega⟩
          rw [e, Finset.card_insert_of_notMem]
          simp only [Finset.mem_filter, not_and, not_le]
          intro _
          exact hi'lt
        rw [h2, hC, hcard]
        push_cast
        rfl
      · intro γ hγ hmem
        have := h4 γ hγ hmem
        rwa [wallRefl_mul_pathElt cs x ω hil] at this
      · intro γ hγ hmem
        have := h5 γ hγ hmem
        rwa [← reflProd_succ_of_mem cs x ω hi] at this
    · -- `n = 1`: `𝔔_1 = {H_1}`
      have hnone : ∀ j ∈ I, ¬j < i := fun j hjI hj => hfirst ⟨j, hjI, hj⟩
      have hcard : (I.filter (· ≤ i)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨i, ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hjI, hj⟩
          exact le_antisymm hj (not_lt.mp (hnone j hjI))
        · rintro rfl
          exact ⟨hi, le_refl _⟩
      refine ⟨{hyperplane (wallRoot cs x ω i)}, ?_,
        isIntersecting_singleton cs (hyperplane_mem_rootHyperplanes cs hroot), rfl, ?_, ?_⟩
      · rw [Set.encard_singleton, hcard]
        rfl
      · intro γ hγ hmem
        have hmem' : hyperplane γ = hyperplane (wallRoot cs x ω i) := hmem
        rw [pt_mul_pt_eq_of_hyperplane_eq cs hγ hroot hmem']
        exact mul_neg_of_pos_of_neg pa
          (pt_pathElt_wallRoot_neg cs hω (Nat.lt_succ_self i) hil)
      · intro γ hγ hmem
        have hmem' : hyperplane γ = hyperplane (wallRoot cs x ω i) := hmem
        rw [pt_mul_pt_eq_of_hyperplane_eq cs hγ hroot hmem']
        exact mul_pos pa (pt_reflProd_succ_wallRoot_pos cs hI hi)

/-- **Theorem 3.1.** Let `ω` be a reduced word, `I` a set of positions satisfying (1.3), `i₁`
its first element and `i ∈ I` its `n`-th element. Then there is a set `𝔔_n ⊆ 𝔓` such that

* C(n): `|𝔔_n| = n`;
* I(n): `𝔔_n` is intersecting;
* H(n): `H_n ∈ 𝔔_n`;
* S(n): every `P ∈ 𝔔_n` separates `x_1 C` and `x_n s_{i_n} C`;
* U(n): no `P ∈ 𝔔_n` separates `x_1 C` and `e_n C`. -/
theorem exists_intersecting_stage [Finite B] {x : W} {ω : List B} (hω : cs.IsReduced ω)
    {I : Finset ℕ} (hI : IsDeletionSequence cs x ω I) {i₁ : ℕ} (hmin : ∀ j ∈ I, i₁ ≤ j)
    {i : ℕ} (hi : i ∈ I) :
    ∃ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))),
      𝔔.encard = (I.filter (· ≤ i)).card ∧ IsIntersecting cs 𝔔 ∧
      hyperplane (wallRoot cs x ω i) ∈ 𝔔 ∧
      (∀ α, IsPosRoot cs α → hyperplane α ∈ 𝔔 →
        Separates α (chamber cs (pathElt cs x ω i₁)) (chamber cs (pathElt cs x ω (i + 1)))) ∧
      (∀ α, IsPosRoot cs α → hyperplane α ∈ 𝔔 →
        ¬Separates α (chamber cs (pathElt cs x ω i₁))
          (chamber cs (reflProd cs x ω I (i + 1)))) := by
  obtain ⟨𝔔, hC, hInt, hH, hS, hU⟩ := exists_stage cs hω hI hmin i hi
  refine ⟨𝔔, hC, hInt, hH, fun α hα hmem => ?_, fun α hα hmem => ?_⟩
  · exact (separates_chamber_iff_pt cs hα.isRoot _ _).mpr (hS α hα.isRoot hmem)
  · exact (not_separates_chamber_iff_pt cs hα.isRoot _ _).mpr (hU α hα.isRoot hmem)

/-- **Theorem 1.4**, proved as in the main text of the paper (§3): "In particular, Theorem 1.4
holds." -/
theorem exists_isIntersecting_of_isDeletionSequence' [Finite B] {x : W} {ω : List B}
    (hω : cs.IsReduced ω) {I : Finset ℕ} (hI : IsDeletionSequence cs x ω I) :
    ∃ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))), IsIntersecting cs 𝔔 ∧ 𝔔.encard = I.card := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, ⟨Set.empty_subset _, fun _ h => absurd h (Set.notMem_empty _)⟩, by simp⟩
  · obtain ⟨𝔔, hC, hInt, -⟩ := exists_stage cs hω hI (i₁ := I.min' hne)
      (fun j hj => Finset.min'_le I j hj) (I.max' hne) (I.max'_mem hne)
    refine ⟨𝔔, hInt, ?_⟩
    rw [hC]
    congr 2
    exact Finset.filter_true_of_mem fun j hj => Finset.le_max' I j hj

end LusztigBound
