/-
Solution file for `comparator`: the statement of `Challenge/AffineA2.lean`, proved in
`LusztigBound/Compute/AffineA2.lean`.
-/
import LusztigBound.Compute.AffineA2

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
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) :=
  by
  have hx : cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 2 * cs.simple 0 * cs.simple 1 *
      cs.simple 0 = cs.wordProd LusztigBound.Compute.AffineA2.word := by
    simp [LusztigBound.Compute.AffineA2.word, CoxeterSystem.wordProd_cons, mul_assoc]
  rw [hx]
  exact LusztigBound.Compute.AffineA2.structConst_word cs hb
