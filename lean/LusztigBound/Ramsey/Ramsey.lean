/-
Ramsey's theorem for edge-colourings of complete graphs with finitely many colours
(paper, Theorem 4.1).
-/
import Mathlib

namespace LusztigBound

universe u v

/-- The bound used in the proof of Ramsey's theorem: `ramseyAux m n` vertices suffice for
symmetric colourings with at most `m` colours whose prescribed clique sizes sum to at most `n`
(see `exists_monochromatic_of_ramseyAux_le`). It is defined by `ramseyAux m 0 = 2` and
`ramseyAux m (n + 1) = m * ramseyAux m n + 2`. -/
def ramseyAux (m : ℕ) : ℕ → ℕ
  | 0 => 2
  | n + 1 => m * ramseyAux m n + 2

/-- **Off-diagonal multicolour Ramsey theorem.** Let `c` be a symmetric colouring of the pairs
of a finite vertex set `s` with colours in a finset `C` of at most `m` colours, and let
`f : κ → ℕ` prescribe a clique size for every colour, with `∑ k ∈ C, f k ≤ n`. If `s` has at
least `ramseyAux m n` elements, then for some colour `k ∈ C` there is a subset `t ⊆ s` with
exactly `f k` elements all of whose pairs have colour `k`. -/
theorem exists_monochromatic_of_ramseyAux_le (m n : ℕ) :
    ∀ {α : Type u} {κ : Type v} (s : Finset α) (C : Finset κ) (c : α → α → κ) (f : κ → ℕ),
      C.card ≤ m → ∑ k ∈ C, f k ≤ n → (∀ a ∈ s, ∀ b ∈ s, a ≠ b → c a b ∈ C) →
      (∀ a ∈ s, ∀ b ∈ s, c a b = c b a) → ramseyAux m n ≤ s.card →
        ∃ k ∈ C, ∃ t : Finset α, t ⊆ s ∧ t.card = f k ∧
          ∀ a ∈ t, ∀ b ∈ t, a ≠ b → c a b = k := by
  classical
  induction n with
  | zero =>
    intro α κ s C c f _ hf hc _ hs
    rcases C.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · -- no colours at all: impossible, since `s` has two distinct elements
      have h2 : 1 < s.card := hs
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
      exact absurd (hc a ha b hb hab) (Finset.notMem_empty _)
    · -- every prescribed size is `0`, so the empty set works
      have hfk : f k = 0 := by
        have := Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) hk
        omega
      exact ⟨k, hk, ∅, Finset.empty_subset _, by simp [hfk], by simp⟩
  | succ n ih =>
    intro α κ s C c f hC hf hc hsymm hs
    have hR : ramseyAux m (n + 1) = m * ramseyAux m n + 2 := rfl
    by_cases h0 : ∃ k ∈ C, f k = 0
    · -- some prescribed size is `0`, so the empty set works
      obtain ⟨k, hk, hfk⟩ := h0
      exact ⟨k, hk, ∅, Finset.empty_subset _, by simp [hfk], by simp⟩
    · -- all prescribed sizes are positive: pick a vertex `v` and look at its neighbourhoods
      have h0' : ∀ k ∈ C, f k ≠ 0 := fun k hk hfk => h0 ⟨k, hk, hfk⟩
      have hspos : 0 < s.card := by omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hspos
      have hmaps : ∀ a ∈ s.erase v, c v a ∈ C := fun a ha =>
        hc v hv a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha).symm
      have hcard : C.card * ramseyAux m n < (s.erase v).card := by
        rw [Finset.card_erase_of_mem hv]
        have := Nat.mul_le_mul_right (ramseyAux m n) hC
        omega
      -- pigeonhole: some colour class `s'` of edges at `v` is large
      obtain ⟨k, hk, hklt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
      obtain ⟨s', hs'⟩ : ∃ s' : Finset α, s' = (s.erase v).filter (fun a => c v a = k) :=
        ⟨_, rfl⟩
      rw [← hs'] at hklt
      have hs's : s' ⊆ s := fun a ha => by
        rw [hs'] at ha
        exact Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1
      have hvs' : v ∉ s' := fun h => by
        rw [hs'] at h
        exact Finset.notMem_erase v s (Finset.mem_filter.mp h).1
      have hcs' : ∀ a ∈ s', c v a = k := fun a ha => by
        rw [hs'] at ha
        exact (Finset.mem_filter.mp ha).2
      -- lower the prescribed size of colour `k` by one and apply the induction hypothesis
      have hsum : ∑ i ∈ C, Function.update f k (f k - 1) i ≤ n := by
        have h1 : ∑ i ∈ C, Function.update f k (f k - 1) i = (f k - 1) + ∑ i ∈ C \ {k}, f i :=
          Finset.sum_update_of_mem hk f (f k - 1)
        have h2 : f k + ∑ i ∈ C \ {k}, f i = ∑ i ∈ C, f i := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.add_sum_erase C f hk
        have := h0' k hk
        omega
      obtain ⟨k', hk', t, hts', htcard, hmono⟩ :=
        ih s' C c (Function.update f k (f k - 1)) hC hsum
          (fun a ha b hb hab => hc a (hs's ha) b (hs's hb) hab)
          (fun a ha b hb => hsymm a (hs's ha) b (hs's hb)) hklt.le
      by_cases hkk : k' = k
      · -- the clique found has colour `k`: add `v` to it
        subst hkk
        refine ⟨k', hk', insert v t, Finset.insert_subset hv (hts'.trans hs's), ?_, ?_⟩
        · have hvt : v ∉ t := fun h => hvs' (hts' h)
          have := h0' k' hk'
          rw [Finset.card_insert_of_notMem hvt, htcard, Function.update_self]
          omega
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · exact hcs' b (hts' hb')
          · rw [hsymm a (hs's (hts' ha')) b hv]
            exact hcs' a (hts' ha')
          · exact hmono a ha' b hb' hab
      · -- the clique found has another colour, whose prescribed size is unchanged
        refine ⟨k', hk', t, hts'.trans hs's, ?_, hmono⟩
        rw [htcard, Function.update_of_ne hkk]

/-- **Ramsey's theorem** (paper, Theorem 4.1). For all `l` and `m` there is `R` such that for
every finite vertex set `s` with at least `R` elements and every symmetric colouring `c` of its
pairs by at most `m` colours, there is a subset `t ⊆ s` with exactly `l` elements all of whose
pairs have the same colour. -/
theorem exists_ramsey_bound (l m : ℕ) :
    ∃ R : ℕ, ∀ {α : Type u} {κ : Type v} (s : Finset α) (C : Finset κ) (c : α → α → κ),
      C.card ≤ m → (∀ a ∈ s, ∀ b ∈ s, a ≠ b → c a b ∈ C) →
      (∀ a ∈ s, ∀ b ∈ s, c a b = c b a) → R ≤ s.card →
        ∃ t : Finset α, t ⊆ s ∧ t.card = l ∧ ∃ k : κ, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → c a b = k := by
  refine ⟨ramseyAux m (m * l), fun {α κ} s C c hC hc hsymm hs => ?_⟩
  have hsum : ∑ _k ∈ C, l ≤ m * l := by
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right l hC
  obtain ⟨k, -, t, hts, htcard, hmono⟩ :=
    exists_monochromatic_of_ramseyAux_le m (m * l) s C c (fun _ => l) hC hsum hc hsymm hs
  exact ⟨t, hts, htcard, k, hmono⟩

end LusztigBound
