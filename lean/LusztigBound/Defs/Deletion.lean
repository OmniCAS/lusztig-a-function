/-
Statement-level definitions for §1.2 of the paper: deletion sequences (condition (1.3)), the
elements `z_I` and the coefficients `ξ_I` of the expansion (1.2).

This file only depends on Mathlib and on `Defs/Hecke.lean`; it is part of what the statements of
`Challenge/Main.lean` and `Challenge/Geometry.lean` mean.
-/
import LusztigBound.Defs.Hecke

namespace LusztigBound

open scoped LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `deleteFrom I k ω` is the subword of `ω` obtained by omitting the letters whose position
lies in `I`, where the positions of `ω` are numbered `k, k + 1, …`. -/
def deleteFrom (I : Finset ℕ) : ℕ → List B → List B
  | _, [] => []
  | k, a :: ω => if k ∈ I then deleteFrom I (k + 1) ω else a :: deleteFrom I (k + 1) ω

/-- Condition (1.3) of the paper for a word `ω = s₀ s₁ ⋯ s_{k-1}` and a set `I` of positions
(numbered from `0`): for every `i ∈ I`,
`x s₀ ⋯ ŝ ⋯ s_{i-1} s_i < x s₀ ⋯ ŝ ⋯ s_{i-1}`, where the letters at the positions of `I` smaller
than `i` are omitted on both sides. (For a simple reflection `s`, `u s < u` in the Bruhat order
means `ℓ(u s) < ℓ(u)`.) -/
def IsDeletionSequence (x : W) (ω : List B) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∃ h : i < ω.length,
    cs.IsRightDescent (x * cs.wordProd (deleteFrom I 0 (ω.take i))) ω[i]

open Classical in
/-- The set of all deletion sequences for `x` and the word `ω`: the index set of the expansion
(1.2). -/
noncomputable def deletionSequences (x : W) (ω : List B) : Finset (Finset ℕ) :=
  (Finset.range ω.length).powerset.filter (IsDeletionSequence cs x ω)

/-- The coefficient `ξ_I = ∏_{i ∈ I} (v^{L(s_i)} - v^{-L(s_i)})` of the expansion (1.2), for a
word `ω = s₀ s₁ ⋯` and a set `I` of positions. -/
noncomputable def WeightFunction.xiProd {cs : CoxeterSystem M W} (L : WeightFunction cs)
    (ω : List B) (I : Finset ℕ) : ℤ[T;T⁻¹] :=
  ∏ i ∈ I, (ω[i]?).elim 1 L.xi

end LusztigBound
