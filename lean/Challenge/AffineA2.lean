/-
Fourteenth challenge file for `comparator`: a structure constant of the affine Weyl group of
type `Ã₂` with `L = ℓ`.

Let `(W, S)` be of type `Ã₂` (`LusztigBound.affineA2`, `LusztigBound/Defs/AffineA2.lean`:
`m(i, j) = 3` for `i ≠ j`), `L = ℓ`, `x = s₀s₁s₀s₂s₀s₁s₀` and `ξ = v - v⁻¹`.

* `affineA2_structConst`: `f_{x,x,x} = 2ξ³ + ξ`.

The statement holds for every group `W` with a Coxeter system of type `Ã₂` and every Hecke
algebra of `(W, S, ℓ)`; such a Coxeter system is `affineA2.toCoxeterSystem`, and a Hecke algebra
is given by `LusztigBound.exists_hecke_algebra` (`Challenge/Main.lean`).

The statement depends on `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Conjecture.lean`
(`WeightFunction.ofLength`) and `LusztigBound/Defs/AffineA2.lean`. `Solution/AffineA2.lean` must
prove the very same statement.
-/
import LusztigBound.Defs.AffineA2
import LusztigBound.Defs.Conjecture

open scoped LaurentPolynomial

universe v w

/-- `f_{x,x,x} = 2ξ³ + ξ` for `x = s₀s₁s₀s₂s₀s₁s₀` in `Ã₂` with `L = ℓ`, `ξ = v - v⁻¹`. -/
theorem LusztigBound.affineA2_structConst {W : Type v} [Group W]
    (cs : CoxeterSystem LusztigBound.affineA2 W) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs (LusztigBound.WeightFunction.ofLength cs) H) :
    hb.structConst
        (cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 2 * cs.simple 0 * cs.simple 1 *
          cs.simple 0)
        (cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 2 * cs.simple 0 * cs.simple 1 *
          cs.simple 0)
        (cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 2 * cs.simple 0 * cs.simple 1 *
          cs.simple 0) =
      2 • (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ 3 +
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) := by
  sorry
