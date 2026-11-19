/-
The Coxeter group of type `B₃` with weights `L(s₀) = L(s₁) = 1`, `L(s₂) = 2`, by tables, and the
failure of `P̃₌` (`KLData.PtildeEq`) for it.

Mathlib's `CoxeterMatrix.B 3`: `m(s₀, s₁) = 3`, `m(s₁, s₂) = 4`, `m(s₀, s₂) = 2`. Write
`u = s₀`, `s = s₁`, `t = s₂`. The data are in `LusztigBound/Compute/B3Data.lean` (generated, and
checked here by the kernel with `decide +kernel`).

The B₃-specific part is `realizes`: the tables describe `W`. It uses the geometric representation
`rho`, which is faithful (`rho_injective`), written with integer matrices in the basis
`α₀, α₁, √2 α₂` (`χ_gen`); every identity in `W` used here is then decided on integer matrices.
-/
import LusztigBound.Compute.Hecke
import LusztigBound.Compute.B3Checks
import LusztigBound.Defs.PtildeEq

open scoped LaurentPolynomial

namespace LusztigBound

/-- `P̃` implies `P̃₌`. -/
theorem KLData.ptildeEq_of_ptilde {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {L : WeightFunction cs} {H : Type*} [Ring H]
    [Algebra ℤ[T;T⁻¹] H] {hb : HeckeBasis cs L H} (D : KLData hb) (hP : D.Ptilde) :
    D.PtildeEq :=
  fun x y z z' hγ har _ => hP x y z z' hγ har

namespace Compute

namespace B3

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.B 3) W)

theorem hword : ∀ w i rest, tables.word w = i :: rest →
    tables.word (tables.sm i w) = rest ∧ (tables.sm i w).val < w.val ∧
      (Mt w).toMatrix = (gen i).toMatrix * (Mt (tables.sm i w)).toMatrix := by
  intro w i rest hw
  have h := wordOK w
  unfold WordOK at h
  change words w = i :: rest at hw
  rw [hw] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, by rw [h3, Mat3.toMatrix_mul]; rfl⟩

theorem hword_nil : ∀ w, tables.word w = [] → w = tables.one := by
  intro w hw
  have h := wordOK w
  unfold WordOK at h
  change words w = [] at hw
  rw [hw] at h
  exact h

theorem ψ_elt (w : Fin 48) : ψ cs (tables.elt cs w) = (Mt w).toMatrix :=
  tables.hom_elt cs (ψ cs) (fun i => (gen i).toMatrix) (ψ_simple cs) (fun w => (Mt w).toMatrix)
    rfl hword_nil (by change (Mt 0).toMatrix = 1; rw [Mt_zero, Mat3.toMatrix_one]) hword w

theorem realizes : tables.Realizes cs :=
  tables.realizes_of_hom cs (ψ cs) (ψ_injective cs) (fun i => (gen i).toMatrix) (ψ_simple cs)
    (fun w => (Mt w).toMatrix) (by decide) rfl hword_nil
    (by change (Mt 0).toMatrix = 1; rw [Mt_zero, Mat3.toMatrix_one]) hword
    (fun i w => by rw [← Mat3.toMatrix_mul]; exact congrArg Mat3.toMatrix (Mt_sm i w))
    (fun a b hab => Mt_injective a b (Mat3.toMatrix_injective hab)) lenOK

/-- A word `ω` whose matrix is `Mt w` is a word for `w`. -/
theorem wordProd_eq {ω : List (Fin 3)} {w : Fin 48} (hω : Mat3.prod (ω.map gen) = Mt w) :
    cs.wordProd ω = tables.elt cs w := by
  apply ψ_injective cs
  rw [ψ_elt, ← hω, Mat3.toMatrix_prod, CoxeterSystem.wordProd, map_list_prod, List.map_map,
    List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => ψ_simple cs i

/-- `z = stu`. -/
theorem elt_z : cs.simple 1 * cs.simple 2 * cs.simple 0 = tables.elt cs 11 := by
  rw [← wordProd_eq cs (ω := [1, 2, 0]) (by decide +kernel)]
  simp [CoxeterSystem.wordProd_cons, mul_assoc]

/-- `z' = tstu`. -/
theorem elt_z' : cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0 = tables.elt cs 19 := by
  rw [← wordProd_eq cs (ω := [2, 1, 2, 0]) (by decide +kernel)]
  simp [CoxeterSystem.wordProd_cons, mul_assoc]

/-- `x = stsus`. -/
theorem elt_x :
    cs.simple 1 * cs.simple 2 * cs.simple 1 * cs.simple 0 * cs.simple 1 = tables.elt cs 24 := by
  rw [← wordProd_eq cs (ω := [1, 2, 1, 0, 1]) (by decide +kernel)]
  simp [CoxeterSystem.wordProd_cons, mul_assoc]

/-- `y = sust`. -/
theorem elt_y : cs.simple 1 * cs.simple 0 * cs.simple 1 * cs.simple 2 = tables.elt cs 18 := by
  rw [← wordProd_eq cs (ω := [1, 0, 1, 2]) (by decide +kernel)]
  simp [CoxeterSystem.wordProd_cons, mul_assoc]

/-! ### Weights -/

/-- The weight function with `L(s₀) = L(s₁) = 1`, `L(s₂) = 2`. -/
noncomputable def weight : WeightFunction cs :=
  (realizes cs).weightFunction wtVal wt_add wt_pos

theorem weight_simple (i : Fin 3) : weight cs (cs.simple i) = ![1, 1, 2] i := by
  rw [weight, (realizes cs).weightFunction_simple]
  fin_cases i <;> rfl

/-! ### The Kazhdan–Lusztig datum -/

variable {L : WeightFunction cs} (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 1)
  (hL₂ : L (cs.simple 2) = 2) {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  (hb : HeckeBasis cs L H) (D : KLData hb)
include hL₀ hL₁ hL₂

theorem weight_eq : ∀ i, L (cs.simple i) = tables.wt i := by
  intro i
  fin_cases i
  · exact hL₀
  · exact hL₁
  · exact hL₂

theorem ev_P (x y : Fin 48) :
    ev (hb.kl ∘ tables.elt cs) (P x y) = hb.kl (tables.elt cs x) * hb.kl (tables.elt cs y) :=
  (realizes cs).ev_prod hb (weight_eq cs hL₀ hL₁ hL₂) klOK prodOK x y

theorem coeff_h (x y z : Fin 48) (m : ℤ) :
    (D.h (tables.elt cs x) (tables.elt cs y) (tables.elt cs z)).coeff m = coeffAt (P x y) z m :=
  (realizes cs).coeff_h_of hb (ev_P cs hL₀ hL₁ hL₂ hb) D x y z m

/-- The values of the **a**-function. -/
theorem a_elt (z : Fin 48) : D.a (tables.elt cs z) = aVal z :=
  (realizes cs).a_eq_of hb (ev_P cs hL₀ hL₁ hL₂ hb) D prod_le (aWit z).1 (aWit z).2 (aWit_spec z)

theorem aFun_mem (w : W) : D.a w ∈ ({0, 1, 2, 3, 6, 7, 12} : Finset ℕ) := by
  obtain ⟨z, rfl⟩ := (realizes cs).surjective w
  rw [a_elt cs hL₀ hL₁ hL₂ hb D]
  exact aVal_mem z

/-- The instance `x = stsus`, `y = sust`, `z = stu`, `z' = tstu` of `P̃₌`. -/
theorem ptildeEq_witness :
    D.a (cs.simple 1 * cs.simple 2 * cs.simple 0) = 3 ∧
      D.a (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0) = 3 ∧
      D.gamma (cs.simple 1 * cs.simple 2 * cs.simple 1 * cs.simple 0 * cs.simple 1)
        (cs.simple 1 * cs.simple 0 * cs.simple 1 * cs.simple 2)
        (cs.simple 1 * cs.simple 2 * cs.simple 0)⁻¹ = 1 ∧
      D.arrowL (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0)
        (cs.simple 1 * cs.simple 2 * cs.simple 0) ∧
      D.eqvL (cs.simple 1 * cs.simple 2 * cs.simple 0)
        (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0) ∧
      ∀ x' : W, D.h x' (cs.simple 1 * cs.simple 0 * cs.simple 1 * cs.simple 2)
        (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0) = 0 := by
  have hL := weight_eq cs hL₀ hL₁ hL₂
  have ha := a_elt cs hL₀ hL₁ hL₂ hb D
  rw [elt_x, elt_y, elt_z, elt_z']
  have hz : D.leL (tables.elt cs 11) (tables.elt cs 19) :=
    (realizes cs).leL_of_pathOK hb hL klOK D pathZ 11 path_z
  have hz' : D.leL (tables.elt cs 19) (tables.elt cs 11) :=
    (realizes cs).leL_of_pathOK hb hL klOK D pathZ' 19 path_z'
  have har : D.arrowL (tables.elt cs 19) (tables.elt cs 11) :=
    (realizes cs).arrowL_of hb hL klOK D (by decide +kernel)
  refine ⟨ha 11, ha 19, ?_, har, ⟨hz, hz'⟩, fun x' => ?_⟩
  · rw [KLData.gamma, inv_inv, ha 11, coeff_h cs hL₀ hL₁ hL₂ hb D]
    exact coeff_gamma
  · obtain ⟨x, rfl⟩ := (realizes cs).surjective x'
    exact (realizes cs).h_eq_zero_of hb (ev_P cs hL₀ hL₁ hL₂ hb) D (zero_row x)

/-- **`P̃₌` fails** for `B₃` with `L(s₀) = L(s₁) = 1`, `L(s₂) = 2`. -/
theorem not_ptildeEq : ¬D.PtildeEq := by
  intro hP
  obtain ⟨ha, ha', hγ, harrow, -, hzero⟩ := ptildeEq_witness cs hL₀ hL₁ hL₂ hb D
  obtain ⟨x', hx'⟩ := hP _ _ _ _ (by rw [hγ]; exact one_ne_zero) harrow (by rw [ha, ha'])
  rw [hzero x'] at hx'
  exact hx' (by simp)

end B3

end Compute

end LusztigBound
