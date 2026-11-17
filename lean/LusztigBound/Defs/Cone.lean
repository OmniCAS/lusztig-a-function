/-
Statement-level definitions for the middle part of Q. Tang, *Lusztig's sharp bound for Hecke
algebras*, hexagon:2611.00210 (§3, Proposition 4.6, Proposition 5.1, Theorem 5.4,
Proposition 5.5): continuation cones, their boundaries, and the canonical simple system of a
reflection subgroup; and (for Lemmas 5.2 and 5.3) the relation "`d` is an additive right suffix of
`x`".

This file is trusted: it fixes what the statements of `Challenge/Boundary.lean` say. It depends
only on the definitions of `LusztigBound/Defs/GeomRep.lean` (the geometric representation `rho`, the
reflections `refl`, positive roots, inversions) and Mathlib.
-/
import LusztigBound.Defs.GeomRep
import Mathlib.Algebra.Group.Subgroup.Lattice

namespace LusztigBound

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The continuation cone `C(w) = {c | ℓ(wc) = ℓ(w) + ℓ(c)}`. -/
def cone (w : W) : Set W :=
  {c | cs.length (w * c) = cs.length w + cs.length c}

/-- The boundary `∂C` of a set `C ⊆ W` (paper, §3): the positive roots `γ` for which there are
`c ∉ C` and `s ∈ S` with `c s ∈ C` and `r_γ c = c s`, i.e. `r_γ = c s c⁻¹`. -/
def boundary (C : Set W) : Set (B →₀ ℝ) :=
  {γ | IsPosRoot cs γ ∧ ∃ (c : W) (s : B), c ∉ C ∧ c * cs.simple s ∈ C ∧
    rho cs (c * cs.simple s * c⁻¹) = refl M γ}

/-- The positive roots `Ψ⁺_R` of a subgroup `R` of `W` (paper, §4): the positive roots `β` whose
reflection `r_β` lies in `R`. (The reflection `r_β` is the element `t ∈ W` which acts as the
reflection in `β` in the geometric representation.) -/
def reflectionRoots (R : Subgroup W) : Set (B →₀ ℝ) :=
  {β | IsPosRoot cs β ∧ ∃ t ∈ R, rho cs t = refl M β}

/-- The **canonical simple system** of a reflection subgroup `R` (Dyer): the roots `β ∈ Ψ⁺_R`
such that `β` is the only element of `Ψ⁺_R` which the reflection `r_β` maps to a negative root,
i.e. `N(r_β) ∩ Ψ⁺_R = {β}`. The corresponding reflections are Dyer's canonical generators of
`R`. -/
def canonicalSimpleSystem (R : Subgroup W) : Set (B →₀ ℝ) :=
  {β | β ∈ reflectionRoots cs R ∧ ∀ t : W, rho cs t = refl M β →
    ∀ δ ∈ reflectionRoots cs R, IsInversion cs t δ → δ = β}

/-- `d` is an **additive right suffix** of `x` (paper, before Lemma 5.2; written `d ≼ x`):
`x = h d` with `ℓ(x) = ℓ(h) + ℓ(d)`. Here `h = x d⁻¹`. -/
def IsSuffix (d x : W) : Prop :=
  cs.length (x * d⁻¹) + cs.length d = cs.length x

end LusztigBound
