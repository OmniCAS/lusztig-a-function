/-
The geometric representation of the Coxeter group of type `B₃` with integer matrices.

For `B₃` (Mathlib's `CoxeterMatrix.B 3`) the geometric representation `rho` has, in the basis
`α₀, α₁, √2 α₂` of `V`, integer matrices (`gen`): `χ_gen` checks the 9 images of basis vectors.
Since `rho` is faithful (`rho_injective`), so is the representation `ψ : W →* Matrix ℤ` by these
integer matrices (`ψ_injective`), and identities in `W` can be decided on integer matrices.
-/
import LusztigBound.Compute.Mat3
import LusztigBound.Roots.RootSystem

namespace LusztigBound

namespace Compute

namespace B3

/-- The simple reflections `s₀, s₁, s₂` in the basis `α₀, α₁, √2 α₂` (row by row). -/
def gen : Fin 3 → Mat3 :=
  ![⟨-1, 1, 0, 0, 1, 0, 0, 0, 1⟩, ⟨1, 0, 0, 1, -1, 2, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0, 1, -1⟩]

/-- The entries of `CoxeterMatrix.B 3`. -/
theorem m_eq (i j : Fin 3) :
    (CoxeterMatrix.B 3) i j = ![![1, 3, 2], ![3, 1, 4], ![2, 4, 1]] i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The scalars `1, 1, √2`. -/
noncomputable def scale : Fin 3 → ℝˣ :=
  ![1, 1, Units.mk0 (Real.sqrt 2) (by positivity)]

/-- The basis `α₀, α₁, √2 α₂` of `V`. -/
noncomputable def basis : Module.Basis (Fin 3) ℝ (Fin 3 →₀ ℝ) :=
  Finsupp.basisSingleOne.unitsSMul scale

theorem basis_apply (j : Fin 3) : basis j = (scale j : ℝ) • simpleRoot j := by
  simp [basis, Module.Basis.unitsSMul_apply, Units.smul_def, simpleRoot]

/-- Integer matrices as endomorphisms of `V`, in the basis `α₀, α₁, √2 α₂`. -/
noncomputable def χ : Matrix (Fin 3) (Fin 3) ℤ →* Module.End ℝ (Fin 3 →₀ ℝ) :=
  ((Matrix.toLinAlgEquiv basis).toRingEquiv.toRingHom.comp
    (Int.castRingHom ℝ).mapMatrix).toMonoidHom

theorem χ_apply (A : Matrix (Fin 3) (Fin 3) ℤ) (j : Fin 3) :
    χ A (basis j) = ∑ k, (A k j : ℝ) • basis k := by
  simp [χ, Matrix.toLinAlgEquiv_self]

theorem χ_injective : Function.Injective χ := by
  intro A A' h
  have h1 : (Int.castRingHom ℝ).mapMatrix A = (Int.castRingHom ℝ).mapMatrix A' :=
    (Matrix.toLinAlgEquiv basis).injective h
  ext i j
  have := congrFun (congrFun h1 i) j
  simpa using this

theorem χ_gen (i : Fin 3) : χ (gen i).toMatrix = refl (CoxeterMatrix.B 3) (simpleRoot i) := by
  refine basis.ext fun j => ?_
  rw [χ_apply, refl_apply, basis_apply j, map_smul, bil_simpleRoot_simpleRoot]
  ext l
  simp only [basis_apply, Finsupp.smul_apply, Finsupp.sub_apply, Fin.sum_univ_three, smul_eq_mul,
    m_eq]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [gen, Mat3.toMatrix, scale, simpleRoot, Real.cos_pi_div_three, Real.cos_pi_div_four,
      Real.cos_pi_div_two, Real.cos_pi] <;> nlinarith [h2]

theorem isLiftable : (CoxeterMatrix.B 3).IsLiftable fun i => (gen i).toMatrix := by
  intro i j
  apply χ_injective
  rw [map_pow, map_mul, χ_gen, χ_gen, map_one]
  exact isLiftable_refl i j

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.B 3) W)

/-- The representation of `W` by the integer matrices `gen`. -/
noncomputable def ψ : W →* Matrix (Fin 3) (Fin 3) ℤ :=
  cs.lift ⟨_, isLiftable⟩

theorem ψ_simple (i : Fin 3) : ψ cs (cs.simple i) = (gen i).toMatrix :=
  cs.lift_apply_simple isLiftable i

theorem rho_eq : rho cs = χ.comp (ψ cs) :=
  cs.ext_simple fun i => by
    rw [MonoidHom.comp_apply, ψ_simple, χ_gen, rho, cs.lift_apply_simple]

/-- `ψ` is faithful, because `rho` is. -/
theorem ψ_injective : Function.Injective (ψ cs) := by
  intro a b hab
  apply rho_injective cs
  rw [rho_eq, MonoidHom.comp_apply, MonoidHom.comp_apply, hab]

end B3

end Compute

end LusztigBound
