/-
The Coxeter matrix of Example 5.3 of the paper.
-/
import Mathlib.GroupTheory.Coxeter.Matrix

namespace LusztigBound

set_option backward.isDefEq.respectTransparency false in
/-- The Coxeter matrix of Example 5.3: `S = {s₁, s₂, s₃, s₄}` (numbered `0, 1, 2, 3` here) with
`m(s₁, s₂) = 6`, `m(s₂, s₃) = m(s₂, s₄) = 3`, and all other pairs of generators commuting. Its
Coxeter graph is a star with centre `s₂`, the edge `s₁ — s₂` carrying the label `6`. -/
def M53 : CoxeterMatrix (Fin 4) where
  M := !![1, 6, 2, 2;
          6, 1, 3, 3;
          2, 3, 1, 2;
          2, 3, 2, 1]

end LusztigBound
