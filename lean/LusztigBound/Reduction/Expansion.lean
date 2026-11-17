/-
The expansion (1.2) of the paper as an identity:

  `T_x T_y = ∑_I ξ_I T_{z_I}`,

where `y = s₀ s₁ ⋯ s_{k-1}` is a reduced expression and `I` runs over the deletion sequences,
i.e. the sets of positions satisfying condition (1.3).
-/
import LusztigBound.Reduction.Hecke
import LusztigBound.Reduction.Deletion

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]

theorem mem_deletionSequences {x : W} {ω : List B} {I : Finset ℕ} :
    I ∈ deletionSequences cs x ω ↔ IsDeletionSequence cs x ω I := by
  classical
  unfold deletionSequences
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨fun i hi => Finset.mem_range.mpr (h.lt_length hi), h⟩⟩

/-! ### Appending a letter to the word -/

section AppendSingleton

variable {x : W} {ω : List B} {s : B} {I : Finset ℕ}

theorem deleteFrom_append_singleton (hI : ∀ i ∈ I, i < ω.length) :
    deleteFrom I 0 (ω ++ [s]) = deleteFrom I 0 ω ++ [s] := by
  rw [deleteFrom_append, zero_add, deleteFrom_cons_of_notMem (fun h => lt_irrefl _ (hI _ h)),
    deleteFrom_nil]

theorem deleteFrom_insert_append_singleton (I : Finset ℕ) (ω : List B) (s : B) :
    deleteFrom (insert ω.length I) 0 (ω ++ [s]) = deleteFrom I 0 ω := by
  rw [deleteFrom_append, zero_add, deleteFrom_cons_of_mem (Finset.mem_insert_self _ _),
    deleteFrom_nil, List.append_nil, deleteFrom_insert_of_le I ω le_rfl]

/-- A set of positions of `ω` is a deletion sequence for `ω s` iff it is one for `ω`. -/
theorem isDeletionSequence_append_singleton_iff (hI : ∀ i ∈ I, i < ω.length) :
    IsDeletionSequence cs x (ω ++ [s]) I ↔ IsDeletionSequence cs x ω I := by
  constructor
  · intro h i hi
    obtain ⟨hlt, hd⟩ := h i hi
    have hi' := hI i hi
    refine ⟨hi', ?_⟩
    rw [List.take_append_of_le_length hi'.le, List.getElem_append_left hi'] at hd
    exact hd
  · intro h i hi
    obtain ⟨hlt, hd⟩ := h i hi
    refine ⟨by simp; omega, ?_⟩
    rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact hd

/-- A set of positions of `ω` together with the last position of `ω s` is a deletion sequence
for `ω s` iff it is one for `ω` and `z_I s < z_I`. -/
theorem isDeletionSequence_insert_append_singleton_iff (hI : ∀ i ∈ I, i < ω.length) :
    IsDeletionSequence cs x (ω ++ [s]) (insert ω.length I) ↔
      IsDeletionSequence cs x ω I ∧
        cs.IsRightDescent (x * cs.wordProd (deleteFrom I 0 ω)) s := by
  have e1 : (ω ++ [s]).take ω.length = ω := by simp
  have e2 : (ω ++ [s])[ω.length]'(by simp) = s := by simp
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨hlt, hd⟩ := h i (Finset.mem_insert_of_mem hi)
      have hi' := hI i hi
      refine ⟨hi', ?_⟩
      rw [List.take_append_of_le_length hi'.le, List.getElem_append_left hi',
        deleteFrom_insert_of_le I _ (by simp)] at hd
      exact hd
    · obtain ⟨hlt, hd⟩ := h ω.length (Finset.mem_insert_self _ _)
      rw [e1, e2, deleteFrom_insert_of_le I ω le_rfl] at hd
      exact hd
  · rintro ⟨h, hd⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨by simp, ?_⟩
      rw [e1, e2, deleteFrom_insert_of_le I ω le_rfl]
      exact hd
    · obtain ⟨hlt, hd'⟩ := h i hi
      refine ⟨by simp; omega, ?_⟩
      rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt,
        deleteFrom_insert_of_le I _ (by simp)]
      exact hd'

theorem WeightFunction.xiProd_append_singleton (L : WeightFunction cs)
    (hI : ∀ i ∈ I, i < ω.length) : L.xiProd (ω ++ [s]) I = L.xiProd ω I := by
  unfold WeightFunction.xiProd
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [List.getElem?_append_left (hI i hi)]

theorem WeightFunction.xiProd_insert_append_singleton (L : WeightFunction cs)
    (hI : ∀ i ∈ I, i < ω.length) :
    L.xiProd (ω ++ [s]) (insert ω.length I) = L.xi s * L.xiProd ω I := by
  unfold WeightFunction.xiProd
  rw [Finset.prod_insert (fun h => lt_irrefl _ (hI _ h))]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun i hi => by rw [List.getElem?_append_left (hI i hi)]

end AppendSingleton

/-! ### The expansion -/

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-- **Equation (1.2).** For a reduced word `ω` of `y`,
`T_x T_y = ∑_I ξ_I T_{z_I}`, where `I` runs over the deletion sequences (the sets of positions
of `ω` satisfying condition (1.3)), `z_I = x s₀ ⋯ ŝ_i ⋯ s_{k-1}` omits the letters at the
positions of `I`, and `ξ_I = ∏_{i ∈ I} (v^{L(s_i)} - v^{-L(s_i)})`. -/
theorem basis_mul_basis_wordProd (x : W) (ω : List B) (hω : cs.IsReduced ω) :
    hb.basis x * hb.basis (cs.wordProd ω) =
      ∑ I ∈ deletionSequences cs x ω,
        L.xiProd ω I • hb.basis (x * cs.wordProd (deleteFrom I 0 ω)) := by
  classical
  induction ω using List.reverseRecOn with
  | nil =>
    have h0 : deletionSequences cs x ([] : List B) = {∅} := by
      ext I
      rw [mem_deletionSequences, Finset.mem_singleton]
      constructor
      · intro h
        refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
        have := h.lt_length hi
        simp at this
      · rintro rfl
        exact isDeletionSequence_empty x []
    rw [h0, Finset.sum_singleton, deleteFrom_nil, cs.wordProd_nil,
      hb.basis_mul_basis x 1 (by simp), mul_one]
    simp [WeightFunction.xiProd]
  | append_singleton ω s ih =>
    have hred : cs.IsReduced ω := by
      have := hω.take ω.length
      simpa using this
    have hlen : cs.length (cs.wordProd ω * cs.simple s) =
        cs.length (cs.wordProd ω) + cs.length (cs.simple s) := by
      have h1 : cs.length (cs.wordProd (ω ++ [s])) = (ω ++ [s]).length := hω
      have h2 : cs.length (cs.wordProd ω) = ω.length := hred
      rw [cs.wordProd_append, cs.wordProd_singleton] at h1
      rw [h1, h2, cs.length_simple]
      simp
    have hDlt : ∀ I ∈ deletionSequences cs x ω, ∀ i ∈ I, i < ω.length := fun I hI i hi =>
      (mem_deletionSequences.mp hI).lt_length hi
    -- the left-hand side
    have hL : hb.basis x * hb.basis (cs.wordProd (ω ++ [s])) =
        ∑ I ∈ deletionSequences cs x ω,
          L.xiProd ω I • hb.basis (x * cs.wordProd (deleteFrom I 0 ω) * cs.simple s) +
        ∑ I ∈ (deletionSequences cs x ω).filter
            (fun I => cs.IsRightDescent (x * cs.wordProd (deleteFrom I 0 ω)) s),
          (L.xi s * L.xiProd ω I) • hb.basis (x * cs.wordProd (deleteFrom I 0 ω)) := by
      rw [cs.wordProd_append, cs.wordProd_singleton, ← hb.basis_mul_basis _ _ hlen, ← mul_assoc,
        ih hred, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [smul_mul_assoc]
      by_cases hd : cs.IsRightDescent (x * cs.wordProd (deleteFrom I 0 ω)) s
      · rw [hb.basis_mul_simple_of_isRightDescent hd, ite_eq_left hd, smul_add, smul_smul,
          mul_comm]
      · rw [hb.basis_mul_simple_of_not_isRightDescent hd, ite_eq_right hd, add_zero]
    -- the index set of the right-hand side
    have hsplit : deletionSequences cs x (ω ++ [s]) = deletionSequences cs x ω ∪
        ((deletionSequences cs x ω).filter
          (fun I => cs.IsRightDescent (x * cs.wordProd (deleteFrom I 0 ω)) s)).image
            (insert ω.length) := by
      ext I'
      rw [mem_deletionSequences, Finset.mem_union, Finset.mem_image]
      constructor
      · intro h
        have hlt : ∀ i ∈ I', i < ω.length + 1 := fun i hi => by
          have := h.lt_length hi
          simpa using this
        by_cases hnI : ω.length ∈ I'
        · right
          have hI : ∀ i ∈ I'.erase ω.length, i < ω.length := fun i hi => by
            have h1 := hlt i (Finset.mem_of_mem_erase hi)
            have h2 := Finset.ne_of_mem_erase hi
            omega
          rw [← Finset.insert_erase hnI] at h
          obtain ⟨h1, h2⟩ := (isDeletionSequence_insert_append_singleton_iff hI).mp h
          exact ⟨I'.erase ω.length, Finset.mem_filter.mpr ⟨mem_deletionSequences.mpr h1, h2⟩,
            Finset.insert_erase hnI⟩
        · left
          have hI : ∀ i ∈ I', i < ω.length := fun i hi => by
            have h1 := hlt i hi
            have h2 : i ≠ ω.length := fun h' => hnI (h' ▸ hi)
            omega
          exact mem_deletionSequences.mpr ((isDeletionSequence_append_singleton_iff hI).mp h)
      · rintro (h | ⟨I, hI, rfl⟩)
        · exact (isDeletionSequence_append_singleton_iff (hDlt _ h)).mpr
            (mem_deletionSequences.mp h)
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hI
          exact (isDeletionSequence_insert_append_singleton_iff (hDlt _ h1)).mpr
            ⟨mem_deletionSequences.mp h1, h2⟩
    have hdisj : Disjoint (deletionSequences cs x ω)
        (((deletionSequences cs x ω).filter
          (fun I => cs.IsRightDescent (x * cs.wordProd (deleteFrom I 0 ω)) s)).image
            (insert ω.length)) := by
      rw [Finset.disjoint_left]
      intro I hI hI'
      obtain ⟨J, -, rfl⟩ := Finset.mem_image.mp hI'
      exact lt_irrefl _ (hDlt _ hI ω.length (Finset.mem_insert_self _ J))
    have hinj : ∀ I ∈ (deletionSequences cs x ω).filter
          (fun I => cs.IsRightDescent (x * cs.wordProd (deleteFrom I 0 ω)) s),
        ∀ J ∈ (deletionSequences cs x ω).filter
          (fun I => cs.IsRightDescent (x * cs.wordProd (deleteFrom I 0 ω)) s),
        insert ω.length I = insert ω.length J → I = J := by
      intro I hI J hJ h
      have hI' : ω.length ∉ I := fun h' =>
        lt_irrefl _ (hDlt _ (Finset.mem_filter.mp hI).1 _ h')
      have hJ' : ω.length ∉ J := fun h' =>
        lt_irrefl _ (hDlt _ (Finset.mem_filter.mp hJ).1 _ h')
      rw [← Finset.erase_insert hI', ← Finset.erase_insert hJ', h]
    rw [hL, hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1
    · refine Finset.sum_congr rfl fun I hI => ?_
      rw [L.xiProd_append_singleton (hDlt _ hI), deleteFrom_append_singleton (hDlt _ hI),
        cs.wordProd_append, cs.wordProd_singleton, mul_assoc]
    · refine Finset.sum_congr rfl fun I hI => ?_
      rw [L.xiProd_insert_append_singleton (hDlt _ (Finset.mem_filter.mp hI).1),
        deleteFrom_insert_append_singleton]

end HeckeBasis

end LusztigBound
