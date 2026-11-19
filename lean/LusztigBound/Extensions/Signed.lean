/-
Hecke algebras with signed weights `L'(s) = ε(s) L(s)`, `ε : W → {±1}` a character.

`T''_w := ε(w) T_w` turns a Hecke basis for the signed weights into one for the positive weights
`L`, and conversely (`SignedHeckeBasis.toHeckeBasis`, `HeckeBasis.toSigned`). Hence the
structure constants for `L'` are `ε(x) ε(y) ε(z)` times those for `L`
(`SignedHeckeBasis.structConst_eq_sign`), and the local sharp bound holds for them
(`SignedHeckeBasis.local_bound`).
-/
import LusztigBound.Defs.Signed
import LusztigBound.Extensions.LocalBound
import LusztigBound.Bounds.Bounds
import LusztigBound.Reduction.HeckeExistence

namespace LusztigBound

open scoped LaurentPolynomial

open LaurentPolynomial

universe u v

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-- The structure constants `f_{x,y,z}` do not depend on the Hecke algebra. -/
theorem HeckeBasis.structConst_eq {H' : Type*} [Ring H'] [Algebra ℤ[T;T⁻¹] H']
    (hb : HeckeBasis cs L H) (hb' : HeckeBasis cs L H') (x y z : W) :
    hb.structConst x y z = hb'.structConst x y z := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced y
  rw [HeckeBasis.structConst, HeckeBasis.structConst, hb.repr_basis_mul_basis_wordProd x z ω hω,
    hb'.repr_basis_mul_basis_wordProd x z ω hω]

namespace Signed

/-- The sign `ε(w)` as a unit of `𝒜 = ℤ[v, v⁻¹]`. -/
noncomputable def unitA (ε : W →* ℤˣ) (w : W) : ℤ[T;T⁻¹]ˣ :=
  Units.map (Int.castRingHom ℤ[T;T⁻¹]).toMonoidHom (ε w)

/-- The basis `ε(w) b_w`. -/
noncomputable def twist (b : Module.Basis W ℤ[T;T⁻¹] H) (ε : W →* ℤˣ) :
    Module.Basis W ℤ[T;T⁻¹] H :=
  b.unitsSMul (unitA ε)

theorem twist_apply (b : Module.Basis W ℤ[T;T⁻¹] H) (ε : W →* ℤˣ) (w : W) :
    twist b ε w = (((ε w : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) • b w := by
  simp [twist, Module.Basis.unitsSMul_apply, Units.smul_def, unitA]

theorem sign_mul_self (u : ℤˣ) : ((u : ℤ) : ℤ[T;T⁻¹]) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem twist_mul_twist (b : Module.Basis W ℤ[T;T⁻¹] H) (ε : W →* ℤˣ)
    (hmul : ∀ w w' : W, cs.length (w * w') = cs.length w + cs.length w' → b w * b w' = b (w * w'))
    (w w' : W) (h : cs.length (w * w') = cs.length w + cs.length w') :
    twist b ε w * twist b ε w' = twist b ε (w * w') := by
  rw [twist_apply, twist_apply, twist_apply, smul_mul_smul_comm, hmul w w' h, map_mul ε,
    Units.val_mul, Int.cast_mul]

theorem twist_sq (b : Module.Basis W ℤ[T;T⁻¹] H) (ε : W →* ℤˣ) (s : W) (p : ℤ[T;T⁻¹])
    (hsq : b s * b s = p • b s + b 1) :
    twist b ε s * twist b ε s =
      ((((ε s : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) * p) • twist b ε s + twist b ε 1 := by
  simp only [twist_apply]
  rw [smul_mul_smul_comm, sign_mul_self, one_smul, hsq, map_one ε, Units.val_one, Int.cast_one,
    one_smul, smul_smul, mul_assoc, mul_comm p, ← mul_assoc, sign_mul_self, one_mul]

theorem sign_mul_xi (u : ℤˣ) (l : ℕ) :
    ((u : ℤ) : ℤ[T;T⁻¹]) * (T (l : ℤ) - T (-(l : ℤ))) = T ((u : ℤ) * l) - T (-((u : ℤ) * l)) := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem sign_mul_xi' (u : ℤˣ) (l : ℕ) :
    ((u : ℤ) : ℤ[T;T⁻¹]) * (T ((u : ℤ) * l) - T (-((u : ℤ) * l))) = T (l : ℤ) - T (-(l : ℤ)) := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

end Signed

open Signed

/-- A Hecke basis for the positive weights `L` gives one for the signed weights `ε L`:
`ε(w) T_w`. -/
noncomputable def HeckeBasis.toSigned (hb : HeckeBasis cs L H) (ε : W →* ℤˣ) :
    SignedHeckeBasis cs L ε H where
  basis := twist hb.basis ε
  basis_mul_basis := twist_mul_twist hb.basis ε hb.basis_mul_basis
  basis_simple_sq i := by
    rw [twist_sq hb.basis ε _ _ (hb.basis_simple_sq i), WeightFunction.xi, sign_mul_xi]

/-- A Hecke basis for the signed weights `ε L` gives one for the positive weights `L`:
`ε(w) T_w`. -/
noncomputable def SignedHeckeBasis.toHeckeBasis {ε : W →* ℤˣ} (hbs : SignedHeckeBasis cs L ε H) :
    HeckeBasis cs L H where
  basis := twist hbs.basis ε
  basis_mul_basis := twist_mul_twist hbs.basis ε hbs.basis_mul_basis
  basis_simple_sq i := by
    rw [twist_sq hbs.basis ε _ _ (hbs.basis_simple_sq i), sign_mul_xi', WeightFunction.xi]

/-- **Existence** of a Hecke algebra for signed weights. -/
theorem SignedHeckeBasis.exists (cs : CoxeterSystem M W) (L : WeightFunction cs) (ε : W →* ℤˣ) :
    ∃ (H : Type v) (_ : Ring H) (_ : Algebra ℤ[T;T⁻¹] H), Nonempty (SignedHeckeBasis cs L ε H) := by
  obtain ⟨H, _, _, ⟨hb⟩⟩ := exists_heckeBasis cs L
  exact ⟨H, _, _, ⟨hb.toSigned ε⟩⟩

/-- **The structure constants for signed weights** are `ε(x) ε(y) ε(z) f_{x,y,z}`. -/
theorem SignedHeckeBasis.structConst_eq_sign {ε : W →* ℤˣ} {H' : Type*} [Ring H']
    [Algebra ℤ[T;T⁻¹] H']
    (hbs : SignedHeckeBasis cs L ε H') (hb : HeckeBasis cs L H) (x y z : W) :
    hbs.structConst x y z = (((ε x * ε y * ε z : ℤˣ) : ℤ)) • hb.structConst x y z := by
  have e : ∀ w, hbs.basis w = (((ε w : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) • hbs.toHeckeBasis.basis w := by
    intro w
    change hbs.basis w = _ • twist hbs.basis ε w
    rw [twist_apply, smul_smul, sign_mul_self, one_smul]
  have hinv : (unitA ε z)⁻¹ = unitA ε z := by
    rw [unitA, ← map_inv, Int.units_inv_eq_self]
  have hr : ∀ v : H', hbs.basis.repr v z =
      (((ε z : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) • hbs.toHeckeBasis.basis.repr v z := by
    intro v
    change _ = _ • (twist hbs.basis ε).repr v z
    rw [twist, Module.Basis.repr_unitsSMul, hinv, Units.smul_def, smul_smul]
    change _ = ((((ε z : ℤˣ) : ℤ) : ℤ[T;T⁻¹]) * (((ε z : ℤˣ) : ℤ) : ℤ[T;T⁻¹])) • _
    rw [sign_mul_self, one_smul]
  have hf := hbs.toHeckeBasis.structConst_eq hb x y z
  unfold HeckeBasis.structConst at hf ⊢
  rw [SignedHeckeBasis.structConst, hr, e x, e y, smul_mul_smul_comm, map_smul,
    Finsupp.smul_apply, hf, smul_smul, ← Int.cast_smul_eq_zsmul ℤ[T;T⁻¹]]
  congr 1
  push_cast
  ring

/-- **The local sharp bound for signed weights.** If `x ∈ W_I`, `y ∈ W_J` and `v^n` occurs in
`f_{x,y,z}` for the weights `ε L`, then `n ≤ L(w_K)` for a finite `W_K` with `K ⊆ I ∩ J`. -/
theorem SignedHeckeBasis.local_bound {ε : W →* ℤˣ} (hbs : SignedHeckeBasis cs L ε H) {I J : Set B}
    {x y z : W} (hx : x ∈ parabolic cs I) (hy : y ∈ parabolic cs J) {n : ℤ}
    (h : (hbs.structConst x y z).coeff n ≠ 0) :
    ∃ (K : Set B) (w : W), K ⊆ I ∩ J ∧ (parabolic cs K : Set W).Finite ∧ IsLongest cs K w ∧
      n ≤ (L w : ℤ) := by
  rw [SignedHeckeBasis.structConst_eq_sign hbs hbs.toHeckeBasis] at h
  have h' : (hbs.toHeckeBasis.structConst x y z).coeff n ≠ 0 := by
    intro hc
    apply h
    rw [AddMonoidAlgebra.coeff_smul_apply, hc, smul_zero]
  exact hbs.toHeckeBasis.local_bound hx hy h'

end LusztigBound
