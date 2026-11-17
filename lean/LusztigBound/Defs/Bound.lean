/-
Statement-level definitions for the explicit bound of the paper (§1.2 and §5): the number
`N'(W) = max {|𝔔| | 𝔔 is intersecting}`.

This file is part of what the statements of `Challenge/Bounds.lean` mean.
-/
import LusztigBound.Defs.TitsCone

namespace LusztigBound

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set of the cardinalities `|𝔔|` of the (finite) intersecting sets `𝔔`. -/
def intersectingCards : Set ℕ :=
  {n | ∃ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))), IsIntersecting cs 𝔔 ∧ 𝔔.encard = n}

/-- `N'(W) := max {|𝔔| | 𝔔 is intersecting}` (paper, §1.2 and §5). By Theorem 1.5 the maximum
exists when `S` is finite. -/
noncomputable def nPrime : ℕ :=
  sSup (intersectingCards cs)

end LusztigBound
