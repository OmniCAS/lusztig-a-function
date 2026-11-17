/-
Deletion sequences (condition (1.3)) and deletion paths: basic properties of `deleteFrom`, and
the translation of a deletion sequence into a deletion path.
-/
import LusztigBound.Defs.Deletion
import LusztigBound.Reduction.Path

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Deletion sequences and deletion paths -/

theorem deleteFrom_nil (I : Finset ℕ) (k : ℕ) : deleteFrom I k ([] : List B) = [] := by
  rw [deleteFrom]

theorem deleteFrom_cons_of_mem {I : Finset ℕ} {k : ℕ} (hk : k ∈ I) (a : B) (ω : List B) :
    deleteFrom I k (a :: ω) = deleteFrom I (k + 1) ω := by
  rw [deleteFrom, ite_eq_left hk]

theorem deleteFrom_cons_of_notMem {I : Finset ℕ} {k : ℕ} (hk : k ∉ I) (a : B) (ω : List B) :
    deleteFrom I k (a :: ω) = a :: deleteFrom I (k + 1) ω := by
  rw [deleteFrom, ite_eq_right hk]

/-- A set of positions satisfying condition (1.3) gives a deletion path whose stays are exactly
these positions. Here the positions of `ω` are numbered from `k`. -/
theorem path_of_deleteFrom (I : Finset ℕ) : ∀ (ω : List B) (k : ℕ) (x : W),
    (∀ j (hj : j < ω.length), k + j ∈ I →
      cs.IsRightDescent (x * cs.wordProd (deleteFrom I k (ω.take j))) ω[j]) →
    Path cs x ω (I.filter fun i => k ≤ i ∧ i < k + ω.length).card
      (x * cs.wordProd (deleteFrom I k ω)) := by
  intro ω
  induction ω with
  | nil =>
    intro k x _
    have h0 : (I.filter fun i => k ≤ i ∧ i < k + ([] : List B).length) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun i _ hi => ?_
      simp only [List.length_nil, add_zero] at hi
      omega
    rw [h0, Finset.card_empty, deleteFrom_nil, cs.wordProd_nil, mul_one]
    exact Path.nil x
  | cons a ω ih =>
    intro k x h
    by_cases hk : k ∈ I
    · -- position `k` is deleted: a stay
      have hdesc : cs.IsRightDescent x a := by
        have h0 := h 0 (by simp) (by simpa using hk)
        simpa [deleteFrom_nil] using h0
      have ih' := ih (k + 1) x (fun j hj hmem => by
        have h1 := h (j + 1) (by simpa using hj) (by rwa [show k + (j + 1) = k + 1 + j by omega])
        rw [List.take_succ_cons, deleteFrom_cons_of_mem hk] at h1
        simpa using h1)
      have hcard : (I.filter fun i => k ≤ i ∧ i < k + (a :: ω).length) =
          insert k (I.filter fun i => k + 1 ≤ i ∧ i < k + 1 + ω.length) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert, List.length_cons]
        constructor
        · rintro ⟨hi, h1, h2⟩
          by_cases hik : i = k
          · exact Or.inl hik
          · exact Or.inr ⟨hi, by omega, by omega⟩
        · rintro (rfl | ⟨hi, h1, h2⟩)
          · exact ⟨hk, le_refl _, by omega⟩
          · exact ⟨hi, by omega, by omega⟩
      rw [hcard, Finset.card_insert_of_notMem (by simp), deleteFrom_cons_of_mem hk]
      exact Path.stay hdesc ih'
    · -- position `k` is kept: a move
      have ih' := ih (k + 1) (x * cs.simple a) (fun j hj hmem => by
        have h1 := h (j + 1) (by simpa using hj) (by rwa [show k + (j + 1) = k + 1 + j by omega])
        rw [List.take_succ_cons, deleteFrom_cons_of_notMem hk, cs.wordProd_cons, ← mul_assoc]
          at h1
        simpa using h1)
      have hcard : (I.filter fun i => k ≤ i ∧ i < k + (a :: ω).length) =
          I.filter fun i => k + 1 ≤ i ∧ i < k + 1 + ω.length := by
        ext i
        simp only [Finset.mem_filter, List.length_cons]
        constructor
        · rintro ⟨hi, h1, h2⟩
          have hik : i ≠ k := by
            rintro rfl
            exact hk hi
          exact ⟨hi, by omega, by omega⟩
        · rintro ⟨hi, h1, h2⟩
          exact ⟨hi, by omega, by omega⟩
      rw [hcard, deleteFrom_cons_of_notMem hk, cs.wordProd_cons, ← mul_assoc]
      exact Path.move ih'

/-- A deletion sequence (condition (1.3)) gives a deletion path with `|I|` stays ending at
`z_I`. -/
theorem path_of_isDeletionSequence {x : W} {ω : List B} {I : Finset ℕ}
    (h : IsDeletionSequence cs x ω I) :
    Path cs x ω I.card (x * cs.wordProd (deleteFrom I 0 ω)) := by
  have h1 := path_of_deleteFrom cs I ω 0 x (fun j hj hmem => by
    obtain ⟨_, hd⟩ := h j (by simpa using hmem)
    exact hd)
  have h2 : (I.filter fun i => 0 ≤ i ∧ i < 0 + ω.length) = I := by
    refine Finset.filter_true_of_mem fun i hi => ⟨Nat.zero_le i, ?_⟩
    obtain ⟨hlt, _⟩ := h i hi
    omega
  rwa [h2] at h1

/-! ### Further properties of `deleteFrom` -/

theorem deleteFrom_append (I : Finset ℕ) : ∀ (ω ω' : List B) (k : ℕ),
    deleteFrom I k (ω ++ ω') = deleteFrom I k ω ++ deleteFrom I (k + ω.length) ω'
  | [], ω', k => by simp [deleteFrom_nil]
  | a :: ω, ω', k => by
    have e : k + (a :: ω).length = k + 1 + ω.length := by simp; omega
    by_cases hk : k ∈ I
    · rw [List.cons_append, deleteFrom_cons_of_mem hk, deleteFrom_cons_of_mem hk,
        deleteFrom_append I ω ω' (k + 1), e]
    · rw [List.cons_append, deleteFrom_cons_of_notMem hk, deleteFrom_cons_of_notMem hk,
        deleteFrom_append I ω ω' (k + 1), e, List.cons_append]

/-- `deleteFrom I k ω` only depends on `I ∩ [k, k + |ω|)`. -/
theorem deleteFrom_congr {I I' : Finset ℕ} : ∀ (ω : List B) (k : ℕ),
    (∀ j, k ≤ j → j < k + ω.length → (j ∈ I ↔ j ∈ I')) → deleteFrom I k ω = deleteFrom I' k ω
  | [], k, _ => by rw [deleteFrom_nil, deleteFrom_nil]
  | a :: ω, k, h => by
    have ih := deleteFrom_congr (I := I) (I' := I') ω (k + 1) (fun j h1 h2 =>
      h j (by omega) (by simp; omega))
    have hk := h k (le_refl k) (by simp)
    by_cases hkI : k ∈ I
    · rw [deleteFrom_cons_of_mem hkI, deleteFrom_cons_of_mem (hk.mp hkI), ih]
    · rw [deleteFrom_cons_of_notMem hkI, deleteFrom_cons_of_notMem (fun h' => hkI (hk.mpr h')), ih]

/-- Positions outside the word do not matter. -/
theorem deleteFrom_insert_of_le (I : Finset ℕ) (ω : List B) {n : ℕ} (hn : ω.length ≤ n) :
    deleteFrom (insert n I) 0 ω = deleteFrom I 0 ω :=
  deleteFrom_congr ω 0 fun j _ hj => by
    have hjn : j ≠ n := by omega
    simp [hjn]

variable {cs}

/-- A deletion sequence consists of positions of the word. -/
theorem IsDeletionSequence.lt_length {x : W} {ω : List B} {I : Finset ℕ}
    (h : IsDeletionSequence cs x ω I) {i : ℕ} (hi : i ∈ I) : i < ω.length :=
  (h i hi).1

theorem isDeletionSequence_empty (x : W) (ω : List B) : IsDeletionSequence cs x ω ∅ :=
  fun i hi => absurd hi (Finset.notMem_empty i)

end LusztigBound
