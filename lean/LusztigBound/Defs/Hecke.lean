/-
Statement-level definitions for the formalization of

  Xiaoyu Chen, Hongsheng Hu,
  *Boundedness of Lusztig's a-function for Coxeter groups of finite rank*,
  arXiv:2503.06432v10 (Invent. Math., 2026).

This file is the *trusted* part of the project: it only fixes what the main theorem says.
It is imported by both `Challenge/Main.lean` (statement with `sorry`) and `Solution/Main.lean`
(statement with proof), and must not depend on anything else in this repository.
-/
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Basis.Defs

namespace LusztigBound

open scoped LaurentPolynomial

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

/-- A *positive weight function* on a Coxeter system `(W, S)` (paper, §1.1):
a map `L : W → ℕ` with `L(ww') = L(w) + L(w')` whenever `ℓ(ww') = ℓ(w) + ℓ(w')`,
and `L(s) > 0` for every simple reflection `s`. -/
structure WeightFunction (cs : CoxeterSystem M W) where
  /-- The underlying function `W → ℕ`. -/
  toFun : W → ℕ
  /-- `L` is additive on length-additive products. -/
  map_mul_of_length_add : ∀ w w' : W,
    cs.length (w * w') = cs.length w + cs.length w' → toFun (w * w') = toFun w + toFun w'
  /-- `L` is positive on simple reflections. -/
  simple_pos : ∀ i : B, 0 < toFun (cs.simple i)

instance (cs : CoxeterSystem M W) : CoeFun (WeightFunction cs) (fun _ => W → ℕ) :=
  ⟨WeightFunction.toFun⟩

/-- The element `v^{L(s)} - v^{-L(s)}` of `𝒜 = ℤ[v, v⁻¹]` attached to a simple reflection. -/
noncomputable def WeightFunction.xi {cs : CoxeterSystem M W} (L : WeightFunction cs) (i : B) :
    ℤ[T;T⁻¹] :=
  LaurentPolynomial.T (L (cs.simple i) : ℤ) - LaurentPolynomial.T (-(L (cs.simple i) : ℤ))

/-- `HeckeBasis cs L H` says that the `𝒜`-algebra `H` (where `𝒜 = ℤ[v, v⁻¹]`) is the
Iwahori–Hecke algebra of the weighted Coxeter system `(W, S, L)` in the sense of the paper, §1.1:
it is a free `𝒜`-module with a basis `T_w` (`w ∈ W`) whose multiplication satisfies

* `T_w T_{w'} = T_{ww'}` if `ℓ(ww') = ℓ(w) + ℓ(w')`;
* `T_s² = (v^{L(s)} - v^{-L(s)}) T_s + T_e` for `s ∈ S`.

These rules determine all structure constants of `H` with respect to the basis `T`. -/
structure HeckeBasis (cs : CoxeterSystem M W) (L : WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] where
  /-- The standard basis `T_w`, `w ∈ W`. -/
  basis : Module.Basis W ℤ[T;T⁻¹] H
  /-- `T_w T_{w'} = T_{ww'}` whenever `ℓ(ww') = ℓ(w) + ℓ(w')`. -/
  basis_mul_basis : ∀ w w' : W, cs.length (w * w') = cs.length w + cs.length w' →
    basis w * basis w' = basis (w * w')
  /-- `T_s² = (v^{L(s)} - v^{-L(s)}) T_s + T_e`. -/
  basis_simple_sq : ∀ i : B,
    basis (cs.simple i) * basis (cs.simple i) = L.xi i • basis (cs.simple i) + basis 1

/-- The structure constants `f_{x,y,z} ∈ 𝒜` of the Hecke algebra, defined by
`T_x T_y = ∑_z f_{x,y,z} T_z` (paper, (1.1)). -/
noncomputable def HeckeBasis.structConst {cs : CoxeterSystem M W} {L : WeightFunction cs}
    {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H) (x y z : W) : ℤ[T;T⁻¹] :=
  hb.basis.repr (hb.basis x * hb.basis y) z

/-- `N` is a *bound* for `(W, S, L)` (paper, §1.1): `v^{-N} f_{x,y,z} ∈ ℤ[v⁻¹]` for all
`x, y, z ∈ W`. Equivalently, every monomial `v^n` occurring in some `f_{x,y,z}` with a nonzero
coefficient has exponent `n ≤ N`. -/
def HeckeBasis.IsBound {cs : CoxeterSystem M W} {L : WeightFunction cs}
    {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H) (N : ℕ) : Prop :=
  ∀ x y z : W, ∀ n : ℤ, (hb.structConst x y z).coeff n ≠ 0 → n ≤ (N : ℤ)

end LusztigBound
