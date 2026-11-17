/-
The linear-algebra step of the proof of Theorem 1.5 (paper, §4): a set of vectors whose Gram
matrix has `1` on the diagonal and a constant `a ≠ 1` off the diagonal has at most
`dim V + 1` elements.
-/
import Mathlib

namespace LusztigBound

/-- If `F v v = 1` for all `v ∈ Q` and `F v w = a` for all distinct `v, w ∈ Q`, with `a ≠ 1`,
then removing any one vector `v₀ ∈ Q` leaves a linearly independent family. (`F` is an arbitrary
bilinear form: neither symmetry nor definiteness is needed.) -/
theorem linearIndepOn_erase_of_gram {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {a : ℝ} (ha : a ≠ 1) (Q : Finset V)
    (h1 : ∀ v ∈ Q, F v v = 1) (h2 : ∀ v ∈ Q, ∀ w ∈ Q, v ≠ w → F v w = a)
    {v₀ : V} (hv₀ : v₀ ∈ Q) :
    LinearIndepOn ℝ id ((Q.erase v₀ : Finset V) : Set V) := by
  rw [linearIndepOn_finset_iff]
  intro c hc
  -- Pair the vanishing combination `∑ v ∈ Q.erase v₀, c v • v = 0` with any `w` on the right.
  have hF : ∀ w, ∑ v ∈ Q.erase v₀, c v * F v w = 0 := by
    intro w
    have h := congrArg (fun x => F x w) hc
    simpa using h
  -- Pairing with `v₀` shows that `a * (sum of the coefficients)` vanishes.
  have hS : a * ∑ v ∈ Q.erase v₀, c v = 0 := by
    rw [Finset.mul_sum, ← hF v₀]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [h2 v (Finset.mem_of_mem_erase hv) v₀ hv₀ (Finset.ne_of_mem_erase hv), mul_comm]
  intro w hw
  have hwQ : w ∈ Q := Finset.mem_of_mem_erase hw
  -- Pairing with `w` gives `(1 - a) * c w + a * (sum of the coefficients) = 0`.
  have h3 : ∑ v ∈ Q.erase v₀, c v * F v w = (1 - a) * c w + a * ∑ v ∈ Q.erase v₀, c v := by
    have h4 : ∑ v ∈ (Q.erase v₀).erase w, c v * F v w =
        a * ∑ v ∈ (Q.erase v₀).erase w, c v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [h2 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) w hwQ
        (Finset.ne_of_mem_erase hv), mul_comm]
    rw [← Finset.add_sum_erase _ _ hw, ← Finset.add_sum_erase _ c hw, h1 w hwQ, h4]
    ring
  have h5 : (1 - a) * c w = 0 := by
    have h6 := hF w
    rw [h3, hS, add_zero] at h6
    exact h6
  rcases mul_eq_zero.mp h5 with h | h
  · exact absurd (sub_eq_zero.mp h).symm ha
  · exact h

/-- If `F v v = 1` for all `v ∈ Q` and `F v w = a` for all distinct `v, w ∈ Q`, with `a ≠ 1`,
then `|Q| ≤ dim V + 1`. (The Gram matrix `(1 - a) I + a J` has rank at least `|Q| - 1`.) -/
theorem card_le_finrank_add_one_of_gram {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {a : ℝ} (ha : a ≠ 1) (Q : Finset V)
    (h1 : ∀ v ∈ Q, F v v = 1) (h2 : ∀ v ∈ Q, ∀ w ∈ Q, v ≠ w → F v w = a) :
    Q.card ≤ Module.finrank ℝ V + 1 := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  · have hli := linearIndepOn_erase_of_gram F ha Q h1 h2 hv₀
    have hcard : (Q.erase v₀).card ≤ Module.finrank ℝ V :=
      LinearIndependent.finset_card_le_finrank hli
    rw [Finset.card_erase_of_mem hv₀] at hcard
    omega

end LusztigBound
