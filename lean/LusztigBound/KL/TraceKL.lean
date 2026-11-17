/-
The trace identity of Lusztig 14.5(a) (G. Lusztig, *Hecke algebras with unequal parameters*,
10.3, 10.4, 14.5):

  `∑_z h_{x,y,z} p_{1,z} = τ(c_x c_y) ≡ δ_{xy,1}`  modulo `𝒜_{<0} = v⁻¹ ℤ[v⁻¹]`,

where `τ(X)` is the coefficient of `T_1` in `X`.

* `HeckeBasis.tau_mul_eq_sum`: `τ(XY) = ∑_x [T_x]X · [T_{x⁻¹}]Y`.
* `HeckeBasis.isNegative_tau_kl_mul_kl`: `τ(c_x c_y) ≡ δ_{xy,1}` modulo `𝒜_{<0}`.
* `KLData.trace`: the identity for a Kazhdan–Lusztig datum.
-/
import LusztigBound.KL.Ideals

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-- `τ(XY) = ∑_x [T_x]X · [T_{x⁻¹}]Y`. -/
theorem tau_mul_eq_sum (X Y : H) :
    hb.basis.repr (X * Y) 1 =
      ∑ x ∈ (hb.basis.repr X).support, hb.basis.repr X x * hb.basis.repr Y x⁻¹ := by
  conv_lhs => rw [← hb.basis.linearCombination_repr X]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul, hb.repr_eq_tau' x⁻¹ Y, inv_inv]

/-- `τ(c_x c_y) ≡ δ_{xy,1}` modulo `𝒜_{<0}`: in `∑_{x'} p_{x',x} p_{x'⁻¹,y}` the term `x' = x`
is `1` when `y = x⁻¹`, and every other term lies in `𝒜_{<0}`. -/
theorem isNegative_tau_kl_mul_kl (x y : W) :
    (x * y = 1 → IsNegative (hb.basis.repr (hb.kl x * hb.kl y) 1 - 1)) ∧
      (x * y ≠ 1 → IsNegative (hb.basis.repr (hb.kl x * hb.kl y) 1)) := by
  classical
  rw [hb.tau_mul_eq_sum]
  have hterm : ∀ x', (x' ≠ x ∨ x'⁻¹ ≠ y) →
      IsNegative (hb.basis.repr (hb.kl x) x' * hb.basis.repr (hb.kl y) x'⁻¹) := by
    rintro x' (h | h)
    · exact (hb.isNegative_repr_kl h).mul_degLE (hb.degCoeff_kl y x'⁻¹)
    · exact IsNegative.degLE_mul (hb.degCoeff_kl x x') (hb.isNegative_repr_kl h)
  constructor
  · intro hxy
    obtain rfl : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
    have hmem : x ∈ (hb.basis.repr (hb.kl x)).support := by
      rw [Finsupp.mem_support_iff, hb.repr_kl_self]
      exact one_ne_zero
    rw [← Finset.add_sum_erase _ _ hmem, hb.repr_kl_self, hb.repr_kl_self, mul_one,
      add_sub_cancel_left]
    exact IsNegative.sum fun x' hx' => hterm x' (Or.inl (Finset.ne_of_mem_erase hx'))
  · intro hxy
    refine IsNegative.sum fun x' _ => hterm x' ?_
    by_cases h : x' = x
    · exact Or.inr fun h' => hxy (by rw [← h', h, mul_inv_cancel])
    · exact Or.inl h

end HeckeBasis

namespace KLData

variable {hb : HeckeBasis cs L H} (D : KLData hb)

/-- `∑_z h_{x,y,z} p_{1,z} = τ(c_x c_y)`. -/
theorem sum_h_mul_p (x y : W) :
    ∑ z ∈ (D.h x y).support, D.h x y z * D.p 1 z = hb.basis.repr (hb.kl x * hb.kl y) 1 := by
  have h := D.mul_eq x y
  rw [D.c_eq] at h
  rw [h, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  unfold KLData.p HeckeBasis.stdCoeff
  rw [D.c_eq]

/-- **Lusztig 14.5(a).** `∑_z h_{x,y,z} p_{1,z} ≡ δ_{xy,1}` modulo `𝒜_{<0}`. -/
theorem trace (x y : W) :
    (x * y = 1 → IsNegative ((∑ z ∈ (D.h x y).support, D.h x y z * D.p 1 z) - 1)) ∧
      (x * y ≠ 1 → IsNegative (∑ z ∈ (D.h x y).support, D.h x y z * D.p 1 z)) := by
  rw [D.sum_h_mul_p]
  exact hb.isNegative_tau_kl_mul_kl x y

end KLData

end LusztigBound
