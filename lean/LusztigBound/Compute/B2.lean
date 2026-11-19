/-
The Coxeter group of type `B₂` with weights `L(s) = 1`, `L(t) = 2`, by tables, and the failure of
Lusztig's auxiliary statement `P̃` (`KLData.Ptilde`) for it.

`S = {s, t}` with `s = s₀`, `t = s₁` (Mathlib's `CoxeterMatrix.B 2`). The eight elements are
numbered `0, …, 7` in the order `1, s, t, st, ts, sts, tst, stst`. The B₂-specific part is
`realizes`: these tables describe `W` (injectivity through the dihedral group of order 8). The
rest is the generic machinery of `LusztigBound/Compute/Hecke.lean` and finite computations done
by the kernel (`decide +kernel`: the kernel itself evaluates them, no extra axiom).

The Kazhdan–Lusztig basis, as expressions in `c_s` and `c_t` (`E`):
`c_{st} = c_s c_t`, `c_{ts} = c_t c_s`, `c_{sts} = c_s c_t c_s`,
`c_{tst} = c_t c_s c_t - (v + v⁻¹) c_t`, `c_{stst} = c_s c_t c_s c_t - (v + v⁻¹) c_s c_t`.
-/
import LusztigBound.Compute.Hecke
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open scoped LaurentPolynomial

namespace LusztigBound

namespace Compute

namespace B2

/-- The tables of `B₂` with `L(s) = 1`, `L(t) = 2`; the elements are `1, s, t, st, ts, sts, tst,
stst`. -/
def tables : Tables (Fin 2) 8 where
  gens := [0, 1]
  one := 0
  word := ![[], [0], [1], [0, 1], [1, 0], [0, 1, 0], [1, 0, 1], [0, 1, 0, 1]]
  sm := ![![1, 0, 3, 2, 5, 4, 7, 6], ![2, 4, 0, 6, 1, 7, 3, 5]]
  len := ![0, 1, 1, 2, 2, 3, 3, 4]
  wt := ![1, 2]

/-- The Kazhdan–Lusztig elements as expressions in `c_s`, `c_t`. -/
def E : Fin 8 → Expr (Fin 2) :=
  ![[(1, 0, [])], [(1, 0, [0])], [(1, 0, [1])], [(1, 0, [0, 1])], [(1, 0, [1, 0])],
    [(1, 0, [0, 1, 0])], [(1, 0, [1, 0, 1]), (-1, 1, [1])],
    [(1, 0, [0, 1, 0, 1]), (-1, 1, [0, 1])]]

/-- `c_s c_w` and `c_t c_w` in the Kazhdan–Lusztig basis. -/
def μ : Fin 2 → Fin 8 → Vec 8 :=
  ![![[(0, 1, 1)], [(-1, 1, 1), (1, 1, 1)], [(0, 3, 1)], [(-1, 3, 1), (1, 3, 1)], [(0, 5, 1)],
      [(-1, 5, 1), (1, 5, 1)], [(0, 7, 1)], [(-1, 7, 1), (1, 7, 1)]],
    ![[(0, 2, 1)], [(0, 4, 1)], [(-2, 2, 1), (2, 2, 1)], [(-1, 2, 1), (1, 2, 1), (0, 6, 1)],
      [(-2, 4, 1), (2, 4, 1)], [(-1, 4, 1), (1, 4, 1), (0, 7, 1)], [(-2, 6, 1), (2, 6, 1)],
      [(-2, 7, 1), (2, 7, 1)]]]

/-- The values of the **a**-function. -/
def aVal : Fin 8 → ℕ := ![0, 1, 2, 2, 2, 2, 3, 6]

/-- For each `z`, a pair `(x, y)` such that `v^{a(z)} c_z` occurs in `c_x c_y`. -/
def aWit : Fin 8 → Fin 8 × Fin 8 :=
  ![(0, 0), (1, 1), (2, 2), (3, 2), (2, 4), (3, 4), (6, 6), (7, 7)]

/-- The values of the weight function `L`. -/
def wtVal : Fin 8 → ℕ := ![0, 1, 2, 3, 3, 4, 5, 6]

/-! ### The finite computations -/

theorem lenOK : tables.LenOK := by decide +kernel

theorem klOK : tables.KLOK E μ := by decide +kernel

/-- No `v^k c_z` with `k > a(z)` occurs in any of the 64 products `c_x c_y`. -/
theorem prod_le : ∀ x y : Fin 8, ∀ t ∈ prodC E μ x y, t.1 ≤ (aVal t.2.1 : ℤ) := by
  decide +kernel

theorem aWit_spec : ∀ z : Fin 8, coeffAt (prodC E μ (aWit z).1 (aWit z).2) z (aVal z) ≠ 0 := by
  decide +kernel

theorem wt_add : ∀ x y : Fin 8, tables.len (tables.mul x y) = tables.len x + tables.len y →
    wtVal (tables.mul x y) = wtVal x + wtVal y := by
  decide +kernel

theorem wt_pos : ∀ i ∈ tables.gens, 0 < wtVal (tables.sm i tables.one) := by
  decide +kernel

/-- `γ_{sts,st,(st)⁻¹} = 1`: the coefficient of `v²` in `h_{sts,st,st}`. -/
theorem coeff_sts_st_st : coeffAt (prodC E μ 5 3) 3 2 = 1 := by decide +kernel

/-- `h_{t,st,tst} = 1`. -/
theorem coeff_t_st_tst : coeffAt (prodC E μ 2 3) 6 0 = 1 := by decide +kernel

/-- `v²` does not occur in any `h_{x',st,tst}`. -/
theorem coeff_st_tst : ∀ x : Fin 8, coeffAt (prodC E μ x 3) 6 2 = 0 := by decide +kernel

/-! ### The tables describe `W` -/

/-- The images of `s` and `t` in the dihedral group of order 8. -/
def gen : Fin 2 → DihedralGroup 4 :=
  ![DihedralGroup.sr 0, DihedralGroup.sr 1]

theorem isLiftable : (CoxeterMatrix.B 2).IsLiftable gen := by
  unfold CoxeterMatrix.IsLiftable
  decide +kernel

theorem prod_gen_injective : ∀ a b : Fin 8,
    ((tables.word a).map gen).prod = ((tables.word b).map gen).prod → a = b := by
  decide +kernel

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.B 2) W)

/-- `W` maps to the dihedral group of order 8. -/
noncomputable def toDihedral : W →* DihedralGroup 4 :=
  cs.lift ⟨gen, isLiftable⟩

theorem toDihedral_wordProd (ω : List (Fin 2)) :
    toDihedral cs (cs.wordProd ω) = (ω.map gen).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact cs.lift_apply_simple isLiftable i

theorem m_eq : (CoxeterMatrix.B 2) 0 1 = 4 := by decide

/-- The braid relation `tsts = stst`. -/
theorem braid : cs.simple 1 * cs.simple 0 * cs.simple 1 * cs.simple 0 =
    cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 1 := by
  have h := cs.simple_mul_simple_pow 0 1
  rw [m_eq] at h
  have h2 : (cs.simple 0 * cs.simple 1) ^ 2 * (cs.simple 0 * cs.simple 1) ^ 2 = 1 := by
    rw [← pow_add]
    exact h
  have h3 := eq_inv_of_mul_eq_one_left h2
  simp only [pow_two, mul_inv_rev, cs.inv_simple, mul_assoc] at h3
  simp only [mul_assoc]
  exact h3.symm

theorem realizes : tables.Realizes cs where
  gens := by decide
  word_one := rfl
  sm := by
    have hb := braid cs
    have hc : ∀ x : W, x * cs.simple 1 * cs.simple 1 = x := fun x => by simp [mul_assoc]
    intro i w
    fin_cases i <;> fin_cases w <;>
      simp [Tables.elt, tables, CoxeterSystem.wordProd_cons, ← mul_assoc, hb, hc]
  injective a b hab := by
    apply prod_gen_injective a b
    rw [← toDihedral_wordProd cs, ← toDihedral_wordProd cs]
    exact congrArg (toDihedral cs) hab
  len := lenOK

/-! ### The elements -/

theorem elt_zero : tables.elt cs 0 = 1 := (realizes cs).elt_one

theorem elt_one : tables.elt cs 1 = cs.simple 0 := by simp [Tables.elt, tables]

theorem elt_two : tables.elt cs 2 = cs.simple 1 := by simp [Tables.elt, tables]

theorem elt_three : tables.elt cs 3 = cs.simple 0 * cs.simple 1 := by
  simp [Tables.elt, tables, CoxeterSystem.wordProd_cons]

theorem elt_four : tables.elt cs 4 = cs.simple 1 * cs.simple 0 := by
  simp [Tables.elt, tables, CoxeterSystem.wordProd_cons]

theorem elt_five : tables.elt cs 5 = cs.simple 0 * cs.simple 1 * cs.simple 0 := by
  simp [Tables.elt, tables, CoxeterSystem.wordProd_cons, mul_assoc]

theorem elt_six : tables.elt cs 6 = cs.simple 1 * cs.simple 0 * cs.simple 1 := by
  simp [Tables.elt, tables, CoxeterSystem.wordProd_cons, mul_assoc]

theorem elt_seven :
    tables.elt cs 7 = cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 1 := by
  simp [Tables.elt, tables, CoxeterSystem.wordProd_cons, mul_assoc]

/-! ### Weights -/

/-- The weight function with `L(s) = 1`, `L(t) = 2`. -/
noncomputable def weight : WeightFunction cs :=
  (realizes cs).weightFunction wtVal wt_add wt_pos

theorem weight_simple_zero : weight cs (cs.simple 0) = 1 :=
  (realizes cs).weightFunction_simple wtVal wt_add wt_pos 0

theorem weight_simple_one : weight cs (cs.simple 1) = 2 :=
  (realizes cs).weightFunction_simple wtVal wt_add wt_pos 1

/-! ### The Kazhdan–Lusztig datum -/

variable {L : WeightFunction cs} (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 2)
  {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H) (D : KLData hb)
include hL₀ hL₁

theorem weight_eq : ∀ i, L (cs.simple i) = tables.wt i := by
  intro i
  fin_cases i
  · exact hL₀
  · exact hL₁

/-- The coefficients of the `h_{x,y,z}`. -/
theorem coeff_h (x y z : Fin 8) (m : ℤ) :
    (D.h (tables.elt cs x) (tables.elt cs y) (tables.elt cs z)).coeff m =
      coeffAt (prodC E μ x y) z m :=
  (realizes cs).coeff_h hb (weight_eq cs hL₀ hL₁) klOK D x y z m

/-- The values of the **a**-function. -/
theorem a_elt (z : Fin 8) : D.a (tables.elt cs z) = aVal z :=
  (realizes cs).a_eq hb (weight_eq cs hL₀ hL₁) klOK D prod_le (aWit z).1 (aWit z).2 (aWit_spec z)

theorem aFun :
    D.a 1 = 0 ∧ D.a (cs.simple 0) = 1 ∧ D.a (cs.simple 1) = 2 ∧
      D.a (cs.simple 0 * cs.simple 1) = 2 ∧ D.a (cs.simple 1 * cs.simple 0) = 2 ∧
      D.a (cs.simple 0 * cs.simple 1 * cs.simple 0) = 2 ∧
      D.a (cs.simple 1 * cs.simple 0 * cs.simple 1) = 3 ∧
      D.a (cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 1) = 6 := by
  have ha := a_elt cs hL₀ hL₁ hb D
  rw [← elt_zero cs, ← elt_seven cs, ← elt_five cs, ← elt_six cs, ← elt_three cs, ← elt_four cs,
    ← elt_one cs, ← elt_two cs]
  exact ⟨ha 0, ha 1, ha 2, ha 3, ha 4, ha 5, ha 6, ha 7⟩

/-- The instance `x = sts`, `y = z = st`, `z' = tst` of `P̃`. -/
theorem ptilde_witness :
    D.a (cs.simple 0 * cs.simple 1) = 2 ∧
      D.a (cs.simple 1 * cs.simple 0 * cs.simple 1) = 3 ∧
      D.gamma (cs.simple 0 * cs.simple 1 * cs.simple 0) (cs.simple 0 * cs.simple 1)
        (cs.simple 0 * cs.simple 1)⁻¹ = 1 ∧
      D.arrowL (cs.simple 1 * cs.simple 0 * cs.simple 1) (cs.simple 0 * cs.simple 1) ∧
      ∀ x' : W, (D.h x' (cs.simple 0 * cs.simple 1)
        (cs.simple 1 * cs.simple 0 * cs.simple 1)).coeff
          (D.a (cs.simple 0 * cs.simple 1) : ℤ) = 0 := by
  have ha := a_elt cs hL₀ hL₁ hb D
  have hc := coeff_h cs hL₀ hL₁ hb D
  rw [← elt_five cs, ← elt_six cs, ← elt_three cs]
  refine ⟨ha 3, ha 6, ?_, ⟨1, ?_⟩, fun x' => ?_⟩
  · rw [KLData.gamma, inv_inv, ha 3, hc]
    exact coeff_sts_st_st
  · rw [← elt_two cs]
    intro h0
    have := hc 2 3 6 0
    rw [h0, coeff_t_st_tst] at this
    simp at this
  · obtain ⟨x, rfl⟩ := (realizes cs).surjective x'
    rw [ha 3, hc]
    exact coeff_st_tst x

/-- **`P̃` fails** for `B₂` with `L(s) = 1`, `L(t) = 2`. -/
theorem not_ptilde : ¬D.Ptilde := by
  intro hP
  obtain ⟨-, -, hγ, harrow, hzero⟩ := ptilde_witness cs hL₀ hL₁ hb D
  obtain ⟨x', hx'⟩ := hP _ _ _ _ (by rw [hγ]; exact one_ne_zero) harrow
  exact hx' (hzero x')

end B2

end Compute

end LusztigBound
