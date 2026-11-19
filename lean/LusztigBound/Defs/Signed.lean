/-
Statement-level definitions for Hecke algebras with signed weights `L'(s) = ε(s) L(s)`.

This file is trusted: it fixes what the statements of `Challenge/Weights.lean` about signed
weights say. It depends only on `LusztigBound/Defs/Hecke.lean` and Mathlib.
-/
import LusztigBound.Defs.Hecke

namespace LusztigBound

open scoped LaurentPolynomial

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

/-- The Hecke algebra for the weights `L'(s) = ε(s) L(s)`, where `L` is a positive weight function
and `ε : W → {±1}` a character: `T_s² = (v^{L'(s)} - v^{-L'(s)}) T_s + 1`. (Every integer-valued
weight function with nonzero values on `S` is of this form; this is not formalized.) -/
structure SignedHeckeBasis (cs : CoxeterSystem M W) (L : WeightFunction cs) (ε : W →* ℤˣ)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] where
  /-- The standard basis `T_w`, `w ∈ W`. -/
  basis : Module.Basis W ℤ[T;T⁻¹] H
  /-- `T_w T_{w'} = T_{ww'}` whenever `ℓ(ww') = ℓ(w) + ℓ(w')`. -/
  basis_mul_basis : ∀ w w' : W, cs.length (w * w') = cs.length w + cs.length w' →
    basis w * basis w' = basis (w * w')
  /-- `T_s² = (v^{ε(s) L(s)} - v^{-ε(s) L(s)}) T_s + T_e`. -/
  basis_simple_sq : ∀ i : B, basis (cs.simple i) * basis (cs.simple i) =
    (LaurentPolynomial.T (((ε (cs.simple i) : ℤˣ) : ℤ) * (L (cs.simple i) : ℤ)) -
      LaurentPolynomial.T (-(((ε (cs.simple i) : ℤˣ) : ℤ) * (L (cs.simple i) : ℤ))) :
        ℤ[T;T⁻¹]) • basis (cs.simple i) + basis 1

/-- The structure constants of a Hecke algebra with signed weights:
`T_x T_y = ∑_z f_{x,y,z} T_z`. -/
noncomputable def SignedHeckeBasis.structConst {cs : CoxeterSystem M W} {L : WeightFunction cs}
    {ε : W →* ℤˣ} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : SignedHeckeBasis cs L ε H)
    (x y z : W) : ℤ[T;T⁻¹] :=
  hb.basis.repr (hb.basis x * hb.basis y) z

end LusztigBound
