/-
Appendix A of the paper: Lemma A.1 and the reformulation of condition (1.3) as a path in the
Bruhat graph.

For `w ∈ W` and a reflection `r`, the elements `w` and `w r` are comparable in the Bruhat order,
and `w r < w` if and only if `ℓ(w r) < ℓ(w)`. All statements of Appendix A compare two elements
that differ by a reflection, so they are written here with lengths; a general definition of the
Bruhat order is not needed.
-/
import LusztigBound.Geometry.ChamberPath

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Reflections and positive roots -/

/-- `w σ_α w⁻¹ = σ_{wα}`. -/
theorem rho_mul_refl_mul_rho_inv (w : W) (α : B →₀ ℝ) :
    rho cs w * refl M α * rho cs w⁻¹ = refl M (rho cs w α) := by
  refine LinearMap.ext fun v => ?_
  show rho cs w (refl M α (rho cs w⁻¹ v)) = refl M (rho cs w α) v
  rw [refl_apply, refl_apply, map_sub, map_smul, rho_rho_inv, bil_rho_left]

/-- Every reflection `t ∈ T` is the reflection in a positive root. -/
theorem exists_isPosRoot_of_isReflection {t : W} (ht : cs.IsReflection t) :
    ∃ α, IsPosRoot cs α ∧ rho cs t = refl M α := by
  obtain ⟨w, i, rfl⟩ := ht
  have hroot : IsRoot cs (rho cs w (simpleRoot i)) := (isRoot_simpleRoot cs i).map_rho w
  rcases hroot.nonneg_or_nonpos with h | h
  · exact ⟨_, ⟨hroot, h⟩, rho_conj_simple cs w i⟩
  · exact ⟨_, ⟨hroot.neg, h.neg⟩, by rw [rho_conj_simple, refl_neg]⟩

/-- An element acting as the reflection in a root is a reflection. -/
theorem isReflection_of_rho_eq_refl {t : W} {α : B →₀ ℝ} (hα : IsRoot cs α)
    (ht : rho cs t = refl M α) : cs.IsReflection t := by
  obtain ⟨w, i, rfl⟩ := hα
  exact ⟨w, i, rho_injective (cs := cs) (by rw [ht, rho_conj_simple])⟩

/-- One half of Humphreys, Proposition 5.7: if `ℓ(w σ_α) > ℓ(w)` for a positive root `α`, then
`w α` is positive. -/
theorem nonneg_rho_of_length_lt_mul : ∀ (n : ℕ) (w : W), cs.length w = n →
    ∀ {α : B →₀ ℝ} {t : W}, IsPosRoot cs α → rho cs t = refl M α →
      cs.length w < cs.length (w * t) → Nonneg (rho cs w α) := by
  intro n
  induction n with
  | zero =>
    intro w hw α t hα _ _
    rw [cs.length_eq_zero_iff.mp hw, rho_one]
    exact hα.nonneg
  | succ n ih =>
    intro w hw α t hα ht hlt
    have hw1 : w ≠ 1 := by
      rintro rfl
      simp at hw
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw1
    have hlen : cs.length (cs.simple i * w) = n := by
      have := cs.isLeftDescent_iff.mp hi
      omega
    have hlt' : cs.length (cs.simple i * w) < cs.length (cs.simple i * w * t) := by
      have h1 := cs.length_simple_mul (w * t) i
      rw [mul_assoc]
      omega
    have h' := ih (cs.simple i * w) hlen hα ht hlt'
    by_contra hneg
    have hroot : IsRoot cs (rho cs w α) := hα.isRoot.map_rho w
    have hnp : Nonpos (rho cs w α) := hroot.nonpos_of_not_nonneg hneg
    -- `s w α` is a positive root made negative by `s`, so it is `α_s`
    have hγ : IsPosRoot cs (rho cs (cs.simple i * w) α) := ⟨hα.isRoot.map_rho _, h'⟩
    have e : rho cs w α = refl M (simpleRoot i) (rho cs (cs.simple i * w) α) := by
      rw [rho_mul, rho_simple, refl_refl (bil_simpleRoot_self M i)]
    have heq : rho cs (cs.simple i * w) α = simpleRoot i := by
      by_contra hne
      have hpos := hγ.refl_simpleRoot hne
      rw [← e] at hpos
      exact hroot.not_nonpos_of_nonneg hpos.nonneg hnp
    -- hence `(s w) t (s w)⁻¹ = s`, i.e. `w t = s w`, which is shorter than `w`
    have hconj : cs.simple i * w * t * (cs.simple i * w)⁻¹ = cs.simple i := by
      apply rho_injective (cs := cs)
      rw [map_mul, map_mul, ht, rho_mul_refl_mul_rho_inv, heq, rho_simple]
    have h2 : cs.simple i * w * t = cs.simple i * (cs.simple i * w) :=
      mul_inv_eq_iff_eq_mul.mp hconj
    have hwt : w * t = cs.simple i * w :=
      mul_left_cancel (a := cs.simple i) (by rw [← mul_assoc]; exact h2)
    rw [hwt] at hlt
    omega

/-- Humphreys, Proposition 5.7: for a positive root `α` with reflection `t = σ_α` and `w ∈ W`,
`w t < w` (i.e. `ℓ(w t) < ℓ(w)`) if and only if `w α ∈ Φ⁻`. -/
theorem length_mul_refl_lt_iff {α : B →₀ ℝ} {t : W} (hα : IsPosRoot cs α)
    (ht : rho cs t = refl M α) (w : W) :
    cs.length (w * t) < cs.length w ↔ Nonpos (rho cs w α) := by
  have hrefl : cs.IsReflection t := isReflection_of_rho_eq_refl cs hα.isRoot ht
  constructor
  · intro h
    have h1 : cs.length (w * t) < cs.length (w * t * t) := by
      rwa [mul_assoc, hrefl.mul_self, mul_one]
    have h2 := nonneg_rho_of_length_lt_mul cs _ (w * t) rfl hα ht h1
    rw [rho_mul, ht, refl_self hα.isRoot.bil_self, map_neg] at h2
    exact nonneg_neg_iff.mp h2
  · intro h
    by_contra hcon
    have h1 : cs.length w < cs.length (w * t) :=
      lt_of_le_of_ne (not_lt.mp hcon) (hrefl.length_mul_left_ne w).symm
    exact (hα.isRoot.map_rho w).not_nonpos_of_nonneg
      (nonneg_rho_of_length_lt_mul cs _ w rfl hα ht h1) h

/-! ### Lemma A.1 -/

/-- **Lemma A.1.** Suppose `t ∈ T` is a reflection, `u, u' ∈ W`, and `t u > u`. Then `u' t < u'`
if and only if `u' t u < u' u`. (Here `u' t u = (u' u)(u⁻¹ t u)` and `u' u` differ by the
reflection `u⁻¹ t u`.) -/
theorem length_mul_refl_mul_lt_iff {t u u' : W} (ht : cs.IsReflection t)
    (h : cs.length u < cs.length (t * u)) :
    cs.length (u' * t) < cs.length u' ↔ cs.length (u' * t * u) < cs.length (u' * u) := by
  obtain ⟨α, hα, hρ⟩ := exists_isPosRoot_of_isReflection cs ht
  -- `u⁻¹ α` is a positive root, with reflection `u⁻¹ t u`
  have h1 : ¬cs.length (u⁻¹ * t) < cs.length u⁻¹ := by
    have e : cs.length (u⁻¹ * t) = cs.length (t * u) := by
      rw [← cs.length_inv, mul_inv_rev, inv_inv, ht.inv]
    rw [e, cs.length_inv]
    exact not_lt.mpr h.le
  have hγ : IsPosRoot cs (rho cs u⁻¹ α) :=
    ⟨hα.isRoot.map_rho _, (hα.isRoot.map_rho u⁻¹).nonneg_of_not_nonpos
      fun hn => h1 ((length_mul_refl_lt_iff cs hα hρ u⁻¹).mpr hn)⟩
  have hr : rho cs (u⁻¹ * t * u) = refl M (rho cs u⁻¹ α) := by
    have := rho_mul_refl_mul_rho_inv cs u⁻¹ α
    rw [inv_inv] at this
    rw [map_mul, map_mul, hρ, this]
  have e : u' * t * u = u' * u * (u⁻¹ * t * u) := by group
  rw [length_mul_refl_lt_iff cs hα hρ u', e, length_mul_refl_lt_iff cs hγ hr (u' * u), rho_mul,
    rho_rho_inv]

/-! ### Condition (1.3) as a path in the Bruhat graph -/

theorem deleteFrom_eq_self {J : Finset ℕ} : ∀ (l : List B) (k : ℕ),
    (∀ j, k ≤ j → j ∉ J) → deleteFrom J k l = l
  | [], k, _ => deleteFrom_nil J k
  | a :: l, k, h => by
    rw [deleteFrom_cons_of_notMem (h k le_rfl),
      deleteFrom_eq_self l (k + 1) fun j hj => h j (by omega)]

/-- The elements `x t_{i_1} ⋯ t_{i_{n-1}} y` and `x t_{i_1} ⋯ t_{i_n} y` of the path (A.1), written
as `u' s u` and `u' u` with `u'` as in (1.3). -/
theorem deleted_split {x : W} {ω : List B} (I : Finset ℕ) {i : ℕ} (hi : i < ω.length)
    (hiI : i ∈ I) :
    x * cs.wordProd (deleteFrom (I.filter (· < i)) 0 ω) =
        x * cs.wordProd (deleteFrom I 0 (ω.take i)) * cs.simple ω[i] *
          cs.wordProd (ω.drop (i + 1)) ∧
      x * cs.wordProd (deleteFrom (I.filter (· ≤ i)) 0 ω) =
        x * cs.wordProd (deleteFrom I 0 (ω.take i)) * cs.wordProd (ω.drop (i + 1)) := by
  have hsplit : ω = ω.take i ++ ω[i] :: ω.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlen : (ω.take i).length = i := by
    rw [List.length_take]
    exact min_eq_left hi.le
  have h1 : deleteFrom (I.filter (· < i)) 0 (ω.take i) = deleteFrom I 0 (ω.take i) := by
    apply deleteFrom_congr
    intro j _ hj
    rw [Nat.zero_add, hlen] at hj
    simp [hj]
  have h2 : deleteFrom (I.filter (· ≤ i)) 0 (ω.take i) = deleteFrom I 0 (ω.take i) := by
    apply deleteFrom_congr
    intro j _ hj
    rw [Nat.zero_add, hlen] at hj
    simp [hj.le]
  constructor
  · conv_lhs => rw [hsplit]
    rw [deleteFrom_append, h1, Nat.zero_add, hlen,
      deleteFrom_eq_self _ i (fun j hj hmem => by
        have := (Finset.mem_filter.mp hmem).2
        omega),
      wordProd_append, wordProd_cons]
    simp only [mul_assoc]
  · conv_lhs => rw [hsplit]
    rw [deleteFrom_append, h2, Nat.zero_add, hlen,
      deleteFrom_cons_of_mem
        (show i ∈ I.filter (· ≤ i) from Finset.mem_filter.mpr ⟨hiI, le_refl i⟩),
      deleteFrom_eq_self _ (i + 1) (fun j hj hmem => by
        have := (Finset.mem_filter.mp hmem).2
        omega),
      wordProd_append]
    simp only [mul_assoc]

/-- **Appendix A, (A.1).** For a reduced word `ω` of `y` and a set `I = {i_1 < ⋯ < i_p}` of
positions of `ω`, condition (1.3) (for all `n`) is equivalent to the path in the Bruhat order

  `x y < x t_{i_1} y < x t_{i_1} t_{i_2} y < ⋯ < x t_{i_1} ⋯ t_{i_p} y`,

where `x t_{i_1} ⋯ t_{i_n} y` is obtained from `x y` by omitting the letters of `ω` at the
positions `i_1, …, i_n`. -/
theorem isDeletionSequence_iff_bruhat_path {x : W} {ω : List B} (hω : cs.IsReduced ω)
    {I : Finset ℕ} (hI : ∀ i ∈ I, i < ω.length) :
    IsDeletionSequence cs x ω I ↔ ∀ i ∈ I,
      cs.length (x * cs.wordProd (deleteFrom (I.filter (· < i)) 0 ω)) <
        cs.length (x * cs.wordProd (deleteFrom (I.filter (· ≤ i)) 0 ω)) := by
  have key : ∀ i ∈ I, ∀ hi : i < ω.length,
      (cs.IsRightDescent (x * cs.wordProd (deleteFrom I 0 (ω.take i))) ω[i] ↔
        cs.length (x * cs.wordProd (deleteFrom (I.filter (· < i)) 0 ω)) <
          cs.length (x * cs.wordProd (deleteFrom (I.filter (· ≤ i)) 0 ω))) := by
    intro i hiI hi
    obtain ⟨e1, e2⟩ := deleted_split cs (x := x) I hi hiI
    rw [e1, e2]
    -- `t = s_i`, `u = s_{i+1} ⋯ s_{k-1}`, and `t u > u` because `ω` is reduced
    have hu : cs.length (cs.wordProd (ω.drop (i + 1))) <
        cs.length (cs.simple ω[i] * cs.wordProd (ω.drop (i + 1))) := by
      have h1 := (hω.drop i).eq
      rw [List.drop_eq_getElem_cons hi, wordProd_cons, List.length_cons] at h1
      rw [h1, (hω.drop (i + 1)).eq]
      exact Nat.lt_succ_self _
    exact length_mul_refl_mul_lt_iff cs (cs.isReflection_simple ω[i]) hu
  constructor
  · intro h i hiI
    obtain ⟨hi, hd⟩ := h i hiI
    exact (key i hiI hi).mp hd
  · intro h i hiI
    exact ⟨hI i hiI, (key i hiI (hI i hiI)).mpr (h i hiI)⟩

/-- The element `z_P = x t_{i_1} t_{i_2} ⋯ t_{i_p} y` of Appendix A is `z_I`: the product
`t_{i_1} ⋯ t_{i_p}` of the reflections `t_i = s_0 ⋯ s_{i-1} s_i s_{i-1} ⋯ s_0` is the inverse of
`reflProd cs 1 ω I ω.length = t_{i_p} ⋯ t_{i_1}`. -/
theorem mul_inv_reflProd_mul_wordProd (x : W) (ω : List B) (I : Finset ℕ) :
    x * (reflProd cs 1 ω I ω.length)⁻¹ * cs.wordProd ω =
      x * cs.wordProd (deleteFrom I 0 ω) := by
  have h := reflProd_mul_deleted cs 1 ω I ω.length
  rw [List.take_length, one_mul, pathElt_of_length_le cs 1 ω (le_refl _), one_mul] at h
  rw [← h, mul_assoc, inv_mul_cancel_left]

end LusztigBound
