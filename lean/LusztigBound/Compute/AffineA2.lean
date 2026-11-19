/-
The Coxeter group of type `Ã₂` with `L = ℓ`: the structure constant `f_{x,x,x}` for
`x = s₀s₁s₀s₂s₀s₁s₀`.

The geometric representation of `Ã₂` has integer matrices in the basis of simple roots
(`rho_simple_ι`), and it is faithful (`rho_injective`); so equality in `W` and right descents
(`isRightDescent_iff_nonpos`) are decided on integer vectors. By (1.2), `f_{x,x,x}` is the sum of
the `ξ_I` over the deletion sequences `I` of the 7 positions of the word with `z_I = x`; the
kernel finds them among the 128 subsets: `{3}`, `{0, 3, 6}`, `{2, 3, 4}`.
-/
import LusztigBound.Defs.AffineA2
import LusztigBound.Defs.Conjecture
import LusztigBound.Roots.RootSystem
import LusztigBound.Bounds.Bounds

namespace LusztigBound

namespace Compute

namespace AffineA2

open scoped LaurentPolynomial

/-- An integer vector `a α₀ + b α₁ + c α₂`. -/
abbrev V3 := ℤ × ℤ × ℤ

/-- The simple reflection `s_i` in the basis of simple roots: `s_i α_i = -α_i` and
`s_i α_j = α_j + α_i` for `j ≠ i`. -/
def r3 (i : Fin 3) (v : V3) : V3 :=
  if i = 0 then (-v.1 + v.2.1 + v.2.2, v.2.1, v.2.2)
  else if i = 1 then (v.1, v.1 - v.2.1 + v.2.2, v.2.2)
  else (v.1, v.2.1, v.1 + v.2.1 - v.2.2)

/-- The action of the product of the word `l`. -/
def act (l : List (Fin 3)) (v : V3) : V3 :=
  l.foldr r3 v

/-- The simple roots. -/
def e3 (j : Fin 3) : V3 :=
  if j = 0 then (1, 0, 0) else if j = 1 then (0, 1, 0) else (0, 0, 1)

/-- `π(l) α_i < 0`: `s_i` is a right descent of `π(l)`. -/
def descB (l : List (Fin 3)) (i : Fin 3) : Bool :=
  decide ((act l (e3 i)).1 ≤ 0 ∧ (act l (e3 i)).2.1 ≤ 0 ∧ (act l (e3 i)).2.2 ≤ 0)

/-- The vector of `V` with integer coordinates `v`. -/
noncomputable def ι (v : V3) : Fin 3 →₀ ℝ :=
  (v.1 : ℝ) • simpleRoot 0 + (v.2.1 : ℝ) • simpleRoot 1 + (v.2.2 : ℝ) • simpleRoot 2

theorem ι_zero (v : V3) : ι v 0 = v.1 := by simp [ι, simpleRoot]
theorem ι_one (v : V3) : ι v 1 = v.2.1 := by simp [ι, simpleRoot]
theorem ι_two (v : V3) : ι v 2 = v.2.2 := by simp [ι, simpleRoot]

theorem ι_injective : Function.Injective ι := by
  intro v v' h
  have h0 := ι_zero v
  have h1 := ι_one v
  have h2 := ι_two v
  rw [h] at h0 h1 h2
  rw [ι_zero] at h0
  rw [ι_one] at h1
  rw [ι_two] at h2
  obtain ⟨a, b, c⟩ := v
  obtain ⟨a', b', c'⟩ := v'
  simp only [Int.cast_inj] at h0 h1 h2
  simp [h0, h1, h2]

theorem simpleRoot_eq (j : Fin 3) : simpleRoot j = ι (e3 j) := by
  fin_cases j <;> ext k <;> fin_cases k <;> simp [ι, e3, simpleRoot]

variable {W : Type*} [Group W] (cs : CoxeterSystem affineA2 W)

theorem rho_simple_ι (i : Fin 3) (v : V3) : rho cs (cs.simple i) (ι v) = ι (r3 i v) := by
  rw [rho, cs.lift_apply_simple, refl_apply]
  have hb : ∀ j : Fin 3, bil affineA2 (simpleRoot i) (simpleRoot j) =
      if i = j then 1 else -1 / 2 := by
    intro j
    rw [bil_simpleRoot_simpleRoot]
    by_cases hij : i = j
    · subst hij
      simp [affineA2]
    · simp [affineA2, hij, Real.cos_pi_div_three]
      norm_num
  have hbil : bil affineA2 (simpleRoot i) (ι v) =
      v.1 * (if i = 0 then 1 else -1 / 2) + v.2.1 * (if i = 1 then 1 else -1 / 2) +
        v.2.2 * (if i = 2 then 1 else -1 / 2) := by
    simp only [ι, map_add, map_smul, hb, smul_eq_mul]
  rw [hbil]
  ext k
  fin_cases i <;> fin_cases k <;> simp [ι, r3, simpleRoot] <;> ring

theorem rho_wordProd_ι (l : List (Fin 3)) (v : V3) :
    rho cs (cs.wordProd l) (ι v) = ι (act l v) := by
  induction l with
  | nil => simp [act]
  | cons i l ih =>
    rw [cs.wordProd_cons, map_mul, Module.End.mul_apply, ih, rho_simple_ι]
    rfl

/-- Right descents, by the sign of `π(l) α_i`. -/
theorem isRightDescent_iff (l : List (Fin 3)) (i : Fin 3) :
    cs.IsRightDescent (cs.wordProd l) i ↔ descB l i = true := by
  rw [isRightDescent_iff_nonpos, simpleRoot_eq, rho_wordProd_ι, descB, decide_eq_true_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [ι_zero] at h0
    rw [ι_one] at h1
    rw [ι_two] at h2
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h0, h1, h2⟩ k
    fin_cases k
    · show ι _ 0 ≤ 0
      rw [ι_zero]
      exact_mod_cast h0
    · show ι _ 1 ≤ 0
      rw [ι_one]
      exact_mod_cast h1
    · show ι _ 2 ≤ 0
      rw [ι_two]
      exact_mod_cast h2

/-- Equality in `W`, by the images of the simple roots. -/
theorem wordProd_eq_iff (l l' : List (Fin 3)) :
    cs.wordProd l = cs.wordProd l' ↔ ∀ j, act l (e3 j) = act l' (e3 j) := by
  constructor
  · intro h j
    apply ι_injective
    rw [← rho_wordProd_ι cs, ← rho_wordProd_ι cs, h]
  · intro h
    apply rho_injective cs
    refine Finsupp.basisSingleOne.ext fun j => ?_
    rw [Finsupp.coe_basisSingleOne]
    change rho cs (cs.wordProd l) (simpleRoot j) = rho cs (cs.wordProd l') (simpleRoot j)
    rw [simpleRoot_eq, rho_wordProd_ι, rho_wordProd_ι, h]

/-- A word all of whose prefixes are lengthened by the next letter is reduced. -/
theorem isReduced_of (l : List (Fin 3))
    (h : ∀ k < l.length, descB (l.take k) (l.getD k 0) = false) : cs.IsReduced l := by
  have key : ∀ k ≤ l.length, cs.length (cs.wordProd (l.take k)) = k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < l.length := hk
      rw [List.take_succ_eq_append_getElem hk', cs.wordProd_append, cs.wordProd_singleton]
      have hnd : ¬cs.IsRightDescent (cs.wordProd (l.take k)) l[k] := by
        rw [isRightDescent_iff]
        have := h k hk'
        rw [List.getD_eq_getElem _ _ hk'] at this
        simp [this]
      rcases cs.length_mul_simple (cs.wordProd (l.take k)) l[k] with h1 | h1
      · rw [h1, ih hk'.le]
      · exact absurd (by unfold CoxeterSystem.IsRightDescent; omega) hnd
  have := key l.length le_rfl
  rwa [List.take_length] at this

/-- The word `s₀ s₁ s₀ s₂ s₀ s₁ s₀`. -/
def word : List (Fin 3) := [0, 1, 0, 2, 0, 1, 0]

theorem word_prefixes : ∀ k < word.length, descB (word.take k) (word.getD k 0) = false := by
  decide +kernel

/-- `I` is a deletion sequence for `(x, word)`, `x = π(word)`, and `z_I = x`: decided on integer
vectors. -/
def goodB (I : Finset ℕ) : Bool :=
  decide ((∀ i ∈ I, i < 7 ∧ descB (word ++ deleteFrom I 0 (word.take i)) (word.getD i 0) = true) ∧
    ∀ j, act (word ++ deleteFrom I 0 word) (e3 j) = act word (e3 j))

/-- The kernel finds the three sets `I` among the 128 subsets of the 7 positions. -/
theorem good_eq :
    (Finset.range 7).powerset.filter (fun I => goodB I = true) = {{3}, {0, 3, 6}, {2, 3, 4}} := by
  decide +kernel

/-- **`f_{x,x,x} = 2ξ³ + ξ`** for `x = s₀s₁s₀s₂s₀s₁s₀` in `Ã₂`, `L = ℓ`,
`ξ = v - v⁻¹`. -/
theorem structConst_word {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : HeckeBasis cs (WeightFunction.ofLength cs) H) :
    hb.structConst (cs.wordProd word) (cs.wordProd word) (cs.wordProd word) =
      2 • (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ 3 +
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) := by
  classical
  have hω : cs.IsReduced word := isReduced_of cs word word_prefixes
  rw [HeckeBasis.structConst, hb.repr_basis_mul_basis_wordProd _ _ word hω, ← Finset.sum_filter]
  have hD : (deletionSequences cs (cs.wordProd word) word).filter
      (fun I => cs.wordProd word * cs.wordProd (deleteFrom I 0 word) = cs.wordProd word) =
        {{3}, {0, 3, 6}, {2, 3, 4}} := by
    rw [← good_eq, deletionSequences, Finset.filter_filter]
    refine Finset.filter_congr fun I _ => ?_
    rw [goodB, decide_eq_true_iff, ← cs.wordProd_append, wordProd_eq_iff]
    refine and_congr ?_ Iff.rfl
    unfold IsDeletionSequence
    refine forall₂_congr fun i _ => ?_
    constructor
    · rintro ⟨hlt, hd⟩
      rw [← cs.wordProd_append, isRightDescent_iff] at hd
      refine ⟨hlt, ?_⟩
      rwa [List.getD_eq_getElem _ _ hlt]
    · rintro ⟨hlt, hd⟩
      refine ⟨hlt, ?_⟩
      rw [← cs.wordProd_append, isRightDescent_iff]
      rwa [List.getD_eq_getElem _ _ hlt] at hd
  rw [hD, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [WeightFunction.xiProd, WeightFunction.xi, WeightFunction.ofLength, word,
    Finset.prod_insert, cs.length_simple]
  ring

end AffineA2

end Compute

end LusztigBound
