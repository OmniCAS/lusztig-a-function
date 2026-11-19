/-
The finite computations for the Coxeter group of type `B₃` with weights `L(s₀) = L(s₁) = 1`,
`L(s₂) = 2`: every table of `LusztigBound/Compute/B3Data.lean` is checked by the kernel
(`decide +kernel`). They are used in `LusztigBound/Compute/B3.lean`.
-/
import LusztigBound.Compute.Tables
import LusztigBound.Compute.B3Data
import LusztigBound.Compute.B3Rep

namespace LusztigBound

namespace Compute

namespace B3

/-- The tables of `B₃` with `L(s₀) = L(s₁) = 1`, `L(s₂) = 2`. -/
def tables : Tables (Fin 3) 48 where
  gens := [0, 1, 2]
  one := 0
  word := words
  sm := smTable
  len := lenTable
  wt := ![1, 1, 2]

/-! ### The finite computations -/

theorem lenOK : tables.LenOK := by decide +kernel

theorem klOK : tables.KLRecOK K μ := by decide +kernel

/-- The 2304 products `c_x c_y`, each checked against the recursion. -/
theorem prodOK : tables.ProdOK μ P := by decide +kernel

theorem prod_le : ∀ x y : Fin 48, ∀ t ∈ P x y, t.1 ≤ (aVal t.2.1 : ℤ) := by decide +kernel

theorem aWit_spec : ∀ z : Fin 48, coeffAt (P (aWit z).1 (aWit z).2) z (aVal z) ≠ 0 := by
  decide +kernel

theorem aVal_mem : ∀ z : Fin 48, aVal z ∈ ({0, 1, 2, 3, 6, 7, 12} : Finset ℕ) := by
  decide +kernel

theorem wt_add : ∀ x y : Fin 48, tables.len (tables.mul x y) = tables.len x + tables.len y →
    wtVal (tables.mul x y) = wtVal x + wtVal y := by
  decide +kernel

theorem wt_pos : ∀ i ∈ tables.gens, 0 < wtVal (tables.sm i tables.one) := by
  decide +kernel

/-- `stu ≤_L tstu`, through a chain. -/
theorem path_z : tables.pathOK μ 11 pathZ = true := by decide +kernel

/-- `tstu ←_L stu`. -/
theorem path_z' : tables.pathOK μ 19 pathZ' = true := by decide +kernel

/-- `γ_{x,y,z⁻¹} = 1`: the coefficient of `v³` in `h_{stsus,sust,stu}`. -/
theorem coeff_gamma : coeffAt (P 24 18) 11 3 = 1 := by decide +kernel

/-- `c_{tstu}` occurs in no `c_{x'} c_{sust}`. -/
theorem zero_row : ∀ x : Fin 48, ∀ t ∈ P x 18, t.2.1 ≠ 19 := by decide +kernel

/-! ### The tables describe `W` -/

/-- The word of `w = s w'` starts with `s` and continues with the word of `w'`, and the matrix of
`w` is that of `s` times that of `w'`. -/
def WordOK (w : Fin 48) : Prop :=
  match words w with
  | [] => w = 0
  | i :: rest =>
    words (smTable i w) = rest ∧ (smTable i w).val < w.val ∧ Mt w = (gen i).mul (Mt (smTable i w))

instance (w : Fin 48) : Decidable (WordOK w) := by
  unfold WordOK; split <;> infer_instance

theorem wordOK : ∀ w, WordOK w := by decide +kernel

theorem Mt_sm : ∀ i w, Mt (smTable i w) = (gen i).mul (Mt w) := by decide +kernel

theorem Mt_injective : ∀ a b, Mt a = Mt b → a = b := by decide +kernel

theorem Mt_zero : Mt 0 = Mat3.one := by decide +kernel

end B3

end Compute

end LusztigBound
