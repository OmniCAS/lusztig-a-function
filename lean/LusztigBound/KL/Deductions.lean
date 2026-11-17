/-
Lusztig's deductions 14.4–14.14 between the conjectures P1–P15
(G. Lusztig, *Hecke algebras with unequal parameters*, §14). The statements to be proved are
listed in `Challenge/Deductions.lean`; this file contains the ones proved so far.

* `KLData.P11_of_P4_P9_P10` (14.11) is in `LusztigBound/KL/Cells.lean`.
* `KLData.P9_of_Ptilde_P4_P8` (14.9) is proved here. It needs nothing beyond the definitions.

The other deductions need facts of the book which are not formalized yet (see
`docs/deductions-plan.md`): the antiautomorphism `T_w ↦ T_{w⁻¹}` and the symmetry under
inversion (14.4, 14.6, 14.10, 14.14), the ideals of Lemma 8.2 (14.7, 14.8, 14.13), the trace
identity 14.5(a) (14.5) and the parabolic subalgebras (14.12).
-/
import LusztigBound.KL.Cells

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

namespace KLData

variable {hb : HeckeBasis cs L H} (D : KLData hb)

/-- **Lusztig 14.9**: `P̃`, P4 and P8 imply P9. Along a chain `z' = z_0 ←_L z_1 ←_L ⋯ ←_L z_n = z`
the function `a` decreases weakly (P4); if `a(z') = a(z)` it is constant. For one step
`b ←_L c` with `a(b) = a(c)`: take `x, y` with `γ_{x,y,c⁻¹} ≠ 0`; by `P̃` there is `x'` with
`γ_{x',y,b⁻¹} ≠ 0`; by P8, `y ∼_L c` and `y ∼_L b`. -/
theorem P9_of_Ptilde_P4_P8 (hP : D.Ptilde) (h4 : D.P4) (h8 : D.P8) : D.P9 := by
  intro z z' hle
  unfold KLData.leL at hle
  induction hle with
  | refl => exact fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail b c hab hbc ih =>
    intro ha
    have h1 : D.a b ≤ D.a z' := h4 b z' (D.leLR_of_leL hab)
    have h2 : D.a c ≤ D.a b := h4 c b (Relation.ReflTransGen.single (Or.inl hbc))
    have hzb : D.a z' = D.a b := by omega
    have hbc' : D.a b = D.a c := by omega
    have e1 : D.eqvL z' b := ih hzb
    have e2 : D.eqvL b c := by
      obtain ⟨x, y, hxy⟩ := D.a_attained c
      have hγ : D.gamma x y c⁻¹ ≠ 0 := by
        unfold KLData.gamma
        rw [inv_inv]
        exact hxy
      obtain ⟨x', hx'⟩ := hP x y c b hγ hbc
      have hγ' : D.gamma x' y b⁻¹ ≠ 0 := by
        unfold KLData.gamma
        rw [inv_inv, hbc']
        exact hx'
      have k1 := (h8 x y c⁻¹ hγ).2.1
      have k2 := (h8 x' y b⁻¹ hγ').2.1
      rw [inv_inv] at k1 k2
      exact ⟨Relation.ReflTransGen.trans k2.2 k1.1, Relation.ReflTransGen.trans k1.2 k2.1⟩
    exact ⟨Relation.ReflTransGen.trans e1.1 e2.1, Relation.ReflTransGen.trans e2.2 e1.2⟩

end KLData

end LusztigBound
