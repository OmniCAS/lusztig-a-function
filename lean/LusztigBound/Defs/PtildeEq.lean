/-
Statement-level definition: Lusztig's auxiliary statement `P̃` with the additional hypothesis
`a(z') = a(z)`.

This file is trusted: it fixes what the statements of `Challenge/CounterexampleB3.lean` say. It
depends only on `LusztigBound/Defs/Cells.lean` and Mathlib.
-/
import LusztigBound.Defs.Cells

namespace LusztigBound

open scoped LaurentPolynomial

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H] {hb : HeckeBasis cs L H}

/-- `P̃₌`: Lusztig's auxiliary statement `P̃` (14.3) with the additional hypothesis `a(z') = a(z)`.
It is implied by `P̃`. It is not in Lusztig's book; it is stated here to record that this weaker
statement fails as well, for type `B₃` with weights `2, 1, 1`. -/
def KLData.PtildeEq (D : KLData hb) : Prop :=
  ∀ x y z z' : W, D.gamma x y z⁻¹ ≠ 0 → D.arrowL z' z → D.a z' = D.a z →
    ∃ x' : W, (D.h x' y z').coeff (D.a z : ℤ) ≠ 0

end LusztigBound
