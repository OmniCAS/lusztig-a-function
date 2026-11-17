/-
Seventh challenge file for `comparator`: the statements of the middle part of

  Qiyue Tang, *Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210,

namely Proposition 4.6, Proposition 5.1, Theorem 5.4 and Proposition 5.5, and of the general
lemmas 4.5, 5.2 and 5.3 (for 5.3, the existence part).

In the paper these are steps of the proof of Lusztig's sharp bound (Conjecture 1.1 of Chen–Hu;
see `Challenge/Sharp.lean`). The formalization of that proof does not follow the paper here: it
replaces Lemma 4.5, Proposition 4.6, Proposition 5.1, Lemma 5.2, Lemma 5.3 and Theorem 5.4 by a
direct induction (`LusztigBound/Sharp/Simple.lean`). **The paper's proofs of these results are
not formalized.** The statements below are the *statements* of Propositions 4.6, 5.1, 5.5 and of
Theorem 5.4, proved in `LusztigBound/Sharp/Boundary.lean` from that induction. Lemma 4.5,
Lemma 5.2 and the existence part of Lemma 5.3 are proved in `LusztigBound/Sharp/TangLemmas.lean`:
Lemma 4.5 as in the paper, Lemma 5.2 by inversion sets instead of the Bruhat subword property, and
Lemma 5.3 by the paper's shortening induction. The assertion of Lemma 5.3 that `z` is the
greatest common additive right suffix (proved in the paper with joins in the weak order) is not
formalized.

Setting of Propositions 4.6, 5.1 and 5.5 ("the element `y` of the paper"): `D` is a bound, the
term `v^D` occurs in `f_{a,y,y}`, and `y` has minimal length among the elements with this
property. `C(y)` is the continuation cone of `y` and `∂C(y)` its boundary.

The statements depend on `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Conjecture.lean` (parabolic
subgroups, longest elements), the definitions of `LusztigBound/Defs/GeomRep.lean` (geometric
representation, roots, inversions) and `LusztigBound/Defs/Cone.lean` (cones, boundaries, the
canonical simple system of a reflection subgroup, additive right suffixes). `Solution/Boundary.lean`
must prove the very same statements.
-/
import LusztigBound.Defs.Cone
import LusztigBound.Defs.Conjecture

open scoped LaurentPolynomial

universe u v w

/-- **The boundary of the element `y` of the paper consists of simple roots**: `∂C(y) = Π_K`,
where `K` is the right descent set of `y`. This is what the direct induction of the
formalization proves; the statements below follow from it. -/
theorem LusztigBound.tang_boundary_simple {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) {D : ℕ} (hD : hb.IsBound D) {a y : W}
    (htop : (hb.structConst a y y).coeff (D : ℤ) ≠ 0)
    (hmin : ∀ a' y' : W, (hb.structConst a' y' y').coeff (D : ℤ) ≠ 0 →
      cs.length y ≤ cs.length y') :
    LusztigBound.boundary cs (LusztigBound.cone cs y) =
      {γ | ∃ i, cs.IsRightDescent y i ∧ γ = LusztigBound.simpleRoot i} := by
  sorry

/-- **Proposition 4.6 of Tang's paper** (statement). For the element `y` of the paper, the
boundary `∂C(y)` is the canonical simple system of the reflection subgroup
`⟨r_γ | γ ∈ ∂C(y)⟩`, and this subgroup is finite. -/
theorem LusztigBound.tang_proposition_4_6 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) {D : ℕ} (hD : hb.IsBound D) {a y : W}
    (htop : (hb.structConst a y y).coeff (D : ℤ) ≠ 0)
    (hmin : ∀ a' y' : W, (hb.structConst a' y' y').coeff (D : ℤ) ≠ 0 →
      cs.length y ≤ cs.length y') :
    (Subgroup.closure {t : W | ∃ γ ∈ LusztigBound.boundary cs (LusztigBound.cone cs y),
        LusztigBound.rho cs t = LusztigBound.refl M γ} : Set W).Finite ∧
      LusztigBound.canonicalSimpleSystem cs
        (Subgroup.closure {t : W | ∃ γ ∈ LusztigBound.boundary cs (LusztigBound.cone cs y),
          LusztigBound.rho cs t = LusztigBound.refl M γ}) =
        LusztigBound.boundary cs (LusztigBound.cone cs y) := by
  sorry

/-- **Proposition 5.1 of Tang's paper** (statement). For the element `y` of the paper there
are `J ⊆ S` with `W_J` finite and `d ∈ W` such that `∂C(y) = d Π_J`. -/
theorem LusztigBound.tang_proposition_5_1 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) {D : ℕ} (hD : hb.IsBound D) {a y : W}
    (htop : (hb.structConst a y y).coeff (D : ℤ) ≠ 0)
    (hmin : ∀ a' y' : W, (hb.structConst a' y' y').coeff (D : ℤ) ≠ 0 →
      cs.length y ≤ cs.length y') :
    ∃ (J : Set B) (d : W), (LusztigBound.parabolic cs J : Set W).Finite ∧
      LusztigBound.boundary cs (LusztigBound.cone cs y) =
        {γ | ∃ i ∈ J, γ = LusztigBound.rho cs d (LusztigBound.simpleRoot i)} := by
  sorry

/-- **Theorem 5.4 of Tang's paper** (statement). Let `C = C(y)` be a continuation cone whose
boundary has the form `∂C = d Π_J` with `W_J` finite. Then there is `K ⊆ S` with `W_K` finite,
with longest element `w_K`, such that `∂C = Π_K` and `C = C(w_K)`; and every `g` with `C(g) = C`
has a factorization `g = p w_K` with `ℓ(g) = ℓ(p) + ℓ(w_K)` and `p` minimal in `p W_K`. -/
theorem LusztigBound.tang_theorem_5_4 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W) (y d : W) (J : Set B)
    (hJ : (LusztigBound.parabolic cs J : Set W).Finite)
    (h : LusztigBound.boundary cs (LusztigBound.cone cs y) =
      {γ | ∃ i ∈ J, γ = LusztigBound.rho cs d (LusztigBound.simpleRoot i)}) :
    ∃ (K : Set B) (wK : W), (LusztigBound.parabolic cs K : Set W).Finite ∧
      LusztigBound.IsLongest cs K wK ∧
      LusztigBound.boundary cs (LusztigBound.cone cs y) =
        {γ | ∃ i ∈ K, γ = LusztigBound.simpleRoot i} ∧
      LusztigBound.cone cs y = LusztigBound.cone cs wK ∧
      ∀ g : W, LusztigBound.cone cs g = LusztigBound.cone cs y → ∃ p : W, g = p * wK ∧
        (∀ i ∈ K, ¬cs.IsRightDescent p i) ∧ cs.length g = cs.length p + cs.length wK := by
  sorry

/-- **Proposition 5.5 of Tang's paper** (statement). For the element `y` of the paper there
are `J ⊆ S` with `W_J` finite, with longest element `w_J`, and `u ∈ W` which is minimal in
`u W_J`, such that `y = u w_J`, `C(y) = C(w_J)` and `ℓ(u w_J u⁻¹) = 2 ℓ(u) + ℓ(w_J)`. -/
theorem LusztigBound.tang_proposition_5_5 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) {D : ℕ} (hD : hb.IsBound D) {a y : W}
    (htop : (hb.structConst a y y).coeff (D : ℤ) ≠ 0)
    (hmin : ∀ a' y' : W, (hb.structConst a' y' y').coeff (D : ℤ) ≠ 0 →
      cs.length y ≤ cs.length y') :
    ∃ (J : Set B) (u w : W), (LusztigBound.parabolic cs J : Set W).Finite ∧
      LusztigBound.IsLongest cs J w ∧
      (∀ k ∈ LusztigBound.parabolic cs J, cs.length (u * k) = cs.length u + cs.length k) ∧
      y = u * w ∧ LusztigBound.cone cs y = LusztigBound.cone cs w ∧
      cs.length (u * w * u⁻¹) = 2 * cs.length u + cs.length w := by
  sorry

/-- **The canonical simple system of a standard parabolic subgroup `W_K` is `Π_K`.** This
checks the definition of the canonical simple system used in Proposition 4.6. -/
theorem LusztigBound.canonical_simple_system_parabolic {B : Type u} {W : Type v}
    [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (K : Set B) :
    LusztigBound.canonicalSimpleSystem cs (LusztigBound.parabolic cs K) =
      {γ | ∃ i ∈ K, γ = LusztigBound.simpleRoot i} := by
  sorry

/-- **Lemma 4.5 of Tang's paper.** For a subgroup `R` of `W` and `w ∈ W`, the set
`N(w) ∩ Ψ⁺_R` is an inversion set of `R`: there is `h ∈ R` such that a positive root `β` of `R`
(a positive root whose reflection lies in `R`) is inverted by `w` iff it is inverted by `h`. (The
paper states it for reflection subgroups; it holds for every subgroup.) -/
theorem LusztigBound.tang_lemma_4_5 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (R : Subgroup W) (w : W) :
    ∃ h ∈ R, ∀ β ∈ LusztigBound.reflectionRoots cs R,
      (LusztigBound.IsInversion cs w β ↔ LusztigBound.IsInversion cs h β) := by
  sorry

/-- **Lemma 5.2 of Tang's paper.** Let `W_J` be finite with longest element `w_J`, and let `q`
be minimal in `q W_J`. If `d` is an additive right suffix of `q w_J` and of every `q s w_J`,
`s ∈ J`, then `d` is an additive right suffix of every element of `q W_J`. -/
theorem LusztigBound.tang_lemma_5_2 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (J : Set B)
    (hJ : (LusztigBound.parabolic cs J : Set W).Finite) (wJ q d : W)
    (hwJ : LusztigBound.IsLongest cs J wJ) (hq : ∀ i ∈ J, ¬cs.IsRightDescent q i)
    (h1 : LusztigBound.IsSuffix cs d (q * wJ))
    (h2 : ∀ i ∈ J, LusztigBound.IsSuffix cs d (q * cs.simple i * wJ)) :
    ∀ k ∈ LusztigBound.parabolic cs J, LusztigBound.IsSuffix cs d (q * k) := by
  sorry

/-- **Lemma 5.3 of Tang's paper, existence part.** Let `W_J` be finite and let `q` be minimal
in `q W_J`. There are `K ⊆ S` with `W_K` finite and `p, z ∈ W` such that `z Π_J = Π_K`, `p` is
minimal in `p W_K`, `p W_K` has no common simple right descent, and for every `k ∈ W_J`:
`q k = p (z k z⁻¹) z` with `z k z⁻¹ ∈ W_K`, `ℓ(z k z⁻¹) = ℓ(k)`, `ℓ(q k) = ℓ(p) + ℓ(k) + ℓ(z)`,
and `z` is an additive right suffix of `q k`. (The paper also asserts that `z` is the *greatest*
common additive right suffix of `q W_J`; that part is not in this statement.) -/
theorem LusztigBound.tang_lemma_5_3 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W) (J : Set B)
    (hJ : (LusztigBound.parabolic cs J : Set W).Finite) (q : W)
    (hq : ∀ i ∈ J, ¬cs.IsRightDescent q i) :
    ∃ (K : Set B) (p z : W), (LusztigBound.parabolic cs K : Set W).Finite ∧
      (∀ i ∈ J, ∃ j ∈ K,
        LusztigBound.rho cs z (LusztigBound.simpleRoot i) = LusztigBound.simpleRoot j) ∧
      (∀ j ∈ K, ∃ i ∈ J,
        LusztigBound.rho cs z (LusztigBound.simpleRoot i) = LusztigBound.simpleRoot j) ∧
      (∀ j ∈ K, ¬cs.IsRightDescent p j) ∧
      (¬∃ s : B, ∀ k ∈ LusztigBound.parabolic cs K, cs.IsRightDescent (p * k) s) ∧
      ∀ k ∈ LusztigBound.parabolic cs J, z * k * z⁻¹ ∈ LusztigBound.parabolic cs K ∧
        q * k = p * (z * k * z⁻¹) * z ∧ cs.length (z * k * z⁻¹) = cs.length k ∧
        cs.length (q * k) = cs.length p + cs.length k + cs.length z ∧
        LusztigBound.IsSuffix cs z (q * k) := by
  sorry
