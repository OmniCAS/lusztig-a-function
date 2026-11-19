/-
Statement-level definition for standard parabolic subgroups as Coxeter systems: the Coxeter matrix
of `W_K`, the restriction of `M` to `K`.

This file is trusted: it fixes what the statements of `Challenge/Extensions.lean` say. It depends
only on `LusztigBound/Defs/Conjecture.lean` and Mathlib.
-/
import LusztigBound.Defs.Conjecture

namespace LusztigBound

/-- The Coxeter matrix of the standard parabolic subgroup `W_K`: the restriction of `M` to `K`,
with entries `M i j` for `i, j ∈ K`. -/
def restrictMatrix {B : Type*} (M : CoxeterMatrix B) (K : Set B) : CoxeterMatrix K where
  M := (M : Matrix B B ℕ).submatrix Subtype.val Subtype.val
  isSymm := M.isSymm.submatrix _
  diagonal i := M.diagonal i
  off_diagonal i j h := M.off_diagonal i j fun e => h (Subtype.ext e)

end LusztigBound
