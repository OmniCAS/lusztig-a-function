/-
Statement-level definitions for the Kazhdan–Lusztig basis and Lusztig's **a**-function
(G. Lusztig, *Hecke algebras with unequal parameters*, §4, §5, §13): the involution of
`𝒜 = ℤ[v, v⁻¹]`, the bar involution of the Hecke algebra, and the characterization of the
Kazhdan–Lusztig basis.

This file is trusted: it fixes what the statements of `Challenge/KL.lean` say. It depends only on
`LusztigBound/Defs/Hecke.lean` and Mathlib.
-/
import LusztigBound.Defs.Hecke

namespace LusztigBound

open scoped LaurentPolynomial

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

/-- The coefficient of `T_y` in an element `h` of the Hecke algebra, with respect to the standard
basis: `h = ∑_y (coefficient of T_y in h) T_y`. -/
noncomputable def HeckeBasis.stdCoeff {cs : CoxeterSystem M W} {L : WeightFunction cs}
    {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H) (h : H) (y : W) :
    ℤ[T;T⁻¹] :=
  hb.basis.repr h y

/-- The involution `¯ : 𝒜 → 𝒜` of the ring `𝒜 = ℤ[v, v⁻¹]` with `v̄ = v⁻¹` (Lusztig, 4.1). -/
noncomputable def barRing : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  (LaurentPolynomial.invert (R := ℤ)).toAlgHom.toRingHom

/-- `p ∈ 𝒜_{<0} = v⁻¹ ℤ[v⁻¹]`: only negative powers of `v` occur in `p` (Lusztig, 5.1). -/
def IsNegative (p : ℤ[T;T⁻¹]) : Prop :=
  ∀ n : ℤ, 0 ≤ n → p.coeff n = 0

/-- `θ` is the **bar involution** of the Hecke algebra `H` (Lusztig, 4.1): a ring homomorphism
`H → H` which is semilinear with respect to `¯ : 𝒜 → 𝒜` and maps `T_s` to `T_s⁻¹` for every
`s ∈ S`. (`T_s⁻¹` is the inverse of `T_s` in `H`; the condition is written `θ(T_s) T_s = 1`.) -/
def HeckeBasis.IsBar {cs : CoxeterSystem M W} {L : WeightFunction cs} {H : Type w} [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H) (θ : H →+* H) : Prop :=
  (∀ (a : ℤ[T;T⁻¹]) (h : H), θ (a • h) = barRing a • θ h) ∧
    ∀ i : B, θ (hb.basis (cs.simple i)) * hb.basis (cs.simple i) = 1

/-- The family `(c_w)_{w ∈ W}` is the **Kazhdan–Lusztig basis** of `H` with respect to the bar
involution `θ` (Lusztig, Theorem 5.2): `c̄_w = c_w` and `c_w ≡ T_w` modulo
`H_{<0} = ⊕_y 𝒜_{<0} T_y`, i.e. every coefficient of `c_w - T_w` in the standard basis lies in
`𝒜_{<0}`. -/
def HeckeBasis.IsKL {cs : CoxeterSystem M W} {L : WeightFunction cs} {H : Type w} [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H) (θ : H →+* H) (c : W → H) : Prop :=
  ∀ w : W, θ (c w) = c w ∧ ∀ y : W, IsNegative (hb.stdCoeff (c w - hb.basis w) y)

end LusztigBound
