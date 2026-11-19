/-
`3 × 3` integer matrices as nine integers, with a multiplication the kernel evaluates quickly,
and their interpretation as Mathlib matrices.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin

namespace LusztigBound

namespace Compute

/-- A `3 × 3` integer matrix, row by row. -/
structure Mat3 where
  a00 : ℤ
  a01 : ℤ
  a02 : ℤ
  a10 : ℤ
  a11 : ℤ
  a12 : ℤ
  a20 : ℤ
  a21 : ℤ
  a22 : ℤ
  deriving DecidableEq

namespace Mat3

/-- The product. -/
def mul (x y : Mat3) : Mat3 :=
  ⟨x.a00 * y.a00 + x.a01 * y.a10 + x.a02 * y.a20, x.a00 * y.a01 + x.a01 * y.a11 + x.a02 * y.a21,
    x.a00 * y.a02 + x.a01 * y.a12 + x.a02 * y.a22,
    x.a10 * y.a00 + x.a11 * y.a10 + x.a12 * y.a20, x.a10 * y.a01 + x.a11 * y.a11 + x.a12 * y.a21,
    x.a10 * y.a02 + x.a11 * y.a12 + x.a12 * y.a22,
    x.a20 * y.a00 + x.a21 * y.a10 + x.a22 * y.a20, x.a20 * y.a01 + x.a21 * y.a11 + x.a22 * y.a21,
    x.a20 * y.a02 + x.a21 * y.a12 + x.a22 * y.a22⟩

/-- The identity. -/
def one : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

/-- The product of a list of matrices. -/
def prod : List Mat3 → Mat3
  | [] => one
  | x :: l => mul x (prod l)

/-- The Mathlib matrix. -/
def toMatrix (x : Mat3) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![x.a00, x.a01, x.a02; x.a10, x.a11, x.a12; x.a20, x.a21, x.a22]

theorem toMatrix_mul (x y : Mat3) : (mul x y).toMatrix = x.toMatrix * y.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, mul, Matrix.mul_apply, Fin.sum_univ_three]

theorem toMatrix_one : one.toMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, one]

theorem toMatrix_prod (l : List Mat3) : (prod l).toMatrix = (l.map toMatrix).prod := by
  induction l with
  | nil => exact toMatrix_one
  | cons x l ih => rw [prod, toMatrix_mul, ih, List.map_cons, List.prod_cons]

theorem toMatrix_injective : Function.Injective toMatrix := by
  intro x y h
  have e : ∀ i j, x.toMatrix i j = y.toMatrix i j := fun i j => by rw [h]
  cases x
  cases y
  have := e 0 0; have := e 0 1; have := e 0 2; have := e 1 0; have := e 1 1; have := e 1 2
  have := e 2 0; have := e 2 1; have := e 2 2
  simp_all [toMatrix]

end Mat3

end Compute

end LusztigBound
