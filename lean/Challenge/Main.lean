/-
Challenge file for `comparator` (https://github.com/leanprover/comparator).

It states the main theorem of

  Xiaoyu Chen, Hongsheng Hu,
  *Boundedness of Lusztig's a-function for Coxeter groups of finite rank*,
  arXiv:2503.06432v10, Theorem 1.3,

with `sorry` as proof, together with the classical fact that the Hecke algebra exists (so that
Theorem 1.3, which is stated for every Hecke algebra, is not vacuous). `Solution/Main.lean` must
prove the very same statements. Everything the statements depend on lives in
`LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Deletion.lean`, `LusztigBound/Defs/Conjecture.lean`
and Mathlib.

The third statement is the expansion (1.2) of `T_x T_y` over deletion sequences, the starting
point of the paper's argument. The fourth says that the number `N_L(W)` of Conjecture 1.1 is
well defined.
-/
import LusztigBound.Defs.Hecke
import LusztigBound.Defs.Deletion
import LusztigBound.Defs.Conjecture

open scoped LaurentPolynomial

universe u v w

/-- **Existence of the Hecke algebra.** For every weighted Coxeter system `(W, S, L)` there is
an algebra `H` over `𝒜 = ℤ[v, v⁻¹]` with a basis `T_w` satisfying the multiplication rules of
the paper (a `HeckeBasis`). Hence the statement of Theorem 1.3 below is not vacuous. -/
theorem LusztigBound.exists_hecke_algebra {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) :
    ∃ (H : Type v) (_ : Ring H) (_ : Algebra ℤ[T;T⁻¹] H),
      Nonempty (LusztigBound.HeckeBasis cs L H) := by
  sorry

/-- **Theorem 1.3** (Chen–Hu). For any positively weighted Coxeter group `(W, S, L)` of finite
rank, there exists a constant `N` which is a bound for `(W, S, L)`: for every Hecke algebra `H`
of `(W, S, L)` with standard basis `T_w`, the structure constants `f_{x,y,z}` defined by
`T_x T_y = ∑_z f_{x,y,z} T_z` satisfy `v^{-N} f_{x,y,z} ∈ ℤ[v⁻¹]`. -/
theorem LusztigBound.theorem_1_3 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) :
    ∃ N : ℕ, ∀ (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
      (hb : LusztigBound.HeckeBasis cs L H), hb.IsBound N := by
  sorry

/-- **Equation (1.2).** Let `ω = s₀ s₁ ⋯ s_{k-1}` be a reduced word of `y`. Then
`T_x T_y = ∑_I ξ_I T_{z_I}`, where `I` runs over the sets of positions of `ω` satisfying
condition (1.3), `z_I = x s₀ ⋯ ŝ_i ⋯ s_{k-1}` omits the letters at the positions in `I`, and
`ξ_I = ∏_{i ∈ I} (v^{L(s_i)} - v^{-L(s_i)})`. -/
theorem LusztigBound.equation_1_2 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (x : W) (ω : List B)
    (hω : cs.IsReduced ω) :
    hb.basis x * hb.basis (cs.wordProd ω) =
      ∑ I ∈ LusztigBound.deletionSequences cs x ω,
        L.xiProd ω I • hb.basis (x * cs.wordProd (LusztigBound.deleteFrom I 0 ω)) := by
  sorry

/-- **The number `N_L(W)` of Conjecture 1.1.** For a Coxeter group of finite rank,
`N_L(W) = max_I L(w_I)` is well defined: it is the greatest of the numbers `L(w_I)`, where `I`
runs over the subsets of `S` with `W_I` finite and `w_I` is the longest element of `W_I`.
(Conjecture 1.1 itself is the proposition `LusztigBound.Conjecture_1_1`, stated in
`LusztigBound/Defs/Conjecture.lean`; it is the subject of `Challenge/Sharp.lean`.) -/
theorem LusztigBound.nL_isGreatest {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) :
    IsGreatest (LusztigBound.longestWeights cs L) (LusztigBound.nL cs L) := by
  sorry
