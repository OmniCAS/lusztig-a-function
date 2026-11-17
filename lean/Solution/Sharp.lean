/-
Solution file for `comparator`: the statements of `Challenge/Sharp.lean`, proved by the
development in `LusztigBound/Sharp/`.
-/
import LusztigBound.Sharp.Main

open scoped LaurentPolynomial

universe u v w

/-- **Conjecture 1.1** (Lusztig, Conjecture 13.4; Tang, Theorem 1.1). For any positively
weighted Coxeter group `(W, S, L)` of finite rank, the number `N_L(W)` is a bound: for every
Hecke algebra `H` of `(W, S, L)` with standard basis `T_w`, the structure constants `f_{x,y,z}`
defined by `T_x T_y = ∑_z f_{x,y,z} T_z` satisfy `v^{-N_L(W)} f_{x,y,z} ∈ ℤ[v⁻¹]`. -/
theorem LusztigBound.conjecture_1_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) :
    LusztigBound.Conjecture_1_1.{u, v, w} cs L :=
  LusztigBound.conjecture_1_1_holds cs L

/-- **Conjecture 1.1, written out.** If `v^n` occurs in a structure constant `f_{x,y,z}` of a
Hecke algebra of `(W, S, L)`, then `n ≤ N_L(W)`. -/
theorem LusztigBound.sharp_bound {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w)
    [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) {x y z : W} {n : ℤ}
    (h : (hb.structConst x y z).coeff n ≠ 0) : n ≤ (LusztigBound.nL cs L : ℤ) :=
  hb.isBound_nL x y z n h

/-- **The bound is attained.** Some structure constant `f_{x,x,x}` has the term `v^{N_L(W)}`,
with coefficient `1`. -/
theorem LusztigBound.sharp_bound_attained {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) :
    ∃ x : W, (hb.structConst x x x).coeff (LusztigBound.nL cs L : ℤ) = 1 :=
  hb.exists_coeff_nL_eq_one

/-- **Lusztig's sharp bound** (Tang, Theorem 1.1): `max deg f_{x,y,z} = N_L(W)`. The number
`N_L(W)` is the least bound for `(W, S, L)`. -/
theorem LusztigBound.sharp_bound_isLeast {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) :
    IsLeast {N : ℕ | hb.IsBound N} (LusztigBound.nL cs L) :=
  hb.isLeast_nL
