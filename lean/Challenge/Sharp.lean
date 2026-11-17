/-
Fourth challenge file for `comparator`: Lusztig's sharp bound, i.e. Conjecture 1.1 of

  Xiaoyu Chen, Hongsheng Hu,
  *Boundedness of Lusztig's a-function for Coxeter groups of finite rank*,
  arXiv:2503.06432v10

(Lusztig, *Hecke algebras with unequal parameters*, Conjecture 13.4), which is the main theorem
of

  Qiyue Tang, *Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210, Theorem 1.1.

For a positively weighted Coxeter group `(W, S, L)` of finite rank let
`N_L(W) = max_I L(w_I)`, where `I` runs over the subsets of `S` with `W_I` finite and `w_I` is
the longest element of `W_I`. The statements: `N_L(W)` is a bound for the degrees of the
structure constants `f_{x,y,z}` (Conjecture 1.1); the bound is attained; and `N_L(W)` is the
least bound, i.e. `max deg f_{x,y,z} = N_L(W)`.

The statements depend on `LusztigBound/Defs/Hecke.lean` (weight functions, Hecke algebra with its
standard basis, structure constants, bound) and `LusztigBound/Defs/Conjecture.lean` (parabolic
subgroups, longest elements, `N_L(W)`, the proposition `Conjecture_1_1`). `Solution/Sharp.lean`
must prove the very same statements.
-/
import LusztigBound.Defs.Conjecture

open scoped LaurentPolynomial

universe u v w

/-- **Conjecture 1.1** (Lusztig, Conjecture 13.4; Tang, Theorem 1.1). For any positively
weighted Coxeter group `(W, S, L)` of finite rank, the number `N_L(W)` is a bound: for every
Hecke algebra `H` of `(W, S, L)` with standard basis `T_w`, the structure constants `f_{x,y,z}`
defined by `T_x T_y = ∑_z f_{x,y,z} T_z` satisfy `v^{-N_L(W)} f_{x,y,z} ∈ ℤ[v⁻¹]`. -/
theorem LusztigBound.conjecture_1_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) :
    LusztigBound.Conjecture_1_1.{u, v, w} cs L := by
  sorry

/-- **Conjecture 1.1, written out.** If `v^n` occurs in a structure constant `f_{x,y,z}` of a
Hecke algebra of `(W, S, L)`, then `n ≤ N_L(W)`. -/
theorem LusztigBound.sharp_bound {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w)
    [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) {x y z : W} {n : ℤ}
    (h : (hb.structConst x y z).coeff n ≠ 0) : n ≤ (LusztigBound.nL cs L : ℤ) := by
  sorry

/-- **The bound is attained.** Some structure constant `f_{x,x,x}` has the term `v^{N_L(W)}`,
with coefficient `1`. -/
theorem LusztigBound.sharp_bound_attained {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) :
    ∃ x : W, (hb.structConst x x x).coeff (LusztigBound.nL cs L : ℤ) = 1 := by
  sorry

/-- **Lusztig's sharp bound** (Tang, Theorem 1.1): `max deg f_{x,y,z} = N_L(W)`. The number
`N_L(W)` is the least bound for `(W, S, L)`. -/
theorem LusztigBound.sharp_bound_isLeast {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) :
    IsLeast {N : ℕ | hb.IsBound N} (LusztigBound.nL cs L) := by
  sorry
