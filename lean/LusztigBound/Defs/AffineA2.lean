/-
The Coxeter matrix of type `Ã₂` (Mathlib has no affine types).

This file is trusted: it fixes what the statement of `Challenge/AffineA2.lean` says. It depends
only on Mathlib.
-/
import Mathlib.GroupTheory.Coxeter.Matrix

namespace LusztigBound

/-- The Coxeter matrix of type `Ã₂`: three generators, `m(i, j) = 3` for `i ≠ j`. -/
def affineA2 : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j => if i = j then 1 else 3
  isSymm := by
    unfold Matrix.IsSymm
    ext i j
    simp [Matrix.transpose_apply, eq_comm]
  diagonal i := by simp
  off_diagonal i j h := by simp [h]

end LusztigBound
