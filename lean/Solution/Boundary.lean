/-
Solution file for `comparator`: the statements of `Challenge/Boundary.lean`, proved in
`LusztigBound/Sharp/Boundary.lean` and `LusztigBound/Sharp/TangLemmas.lean`.
-/
import LusztigBound.Sharp.TangLemmas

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
      {γ | ∃ i, cs.IsRightDescent y i ∧ γ = LusztigBound.simpleRoot i} :=
  LusztigBound.boundary_eq_of_simple cs (hb.simple_of_mem_boundary_of_minimal hD htop hmin)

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
        LusztigBound.boundary cs (LusztigBound.cone cs y) :=
  LusztigBound.canonicalSimpleSystem_boundary cs
    (hb.simple_of_mem_boundary_of_minimal hD htop hmin)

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
        {γ | ∃ i ∈ J, γ = LusztigBound.rho cs d (LusztigBound.simpleRoot i)} :=
  hb.exists_boundary_eq_of_minimal hD htop hmin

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
  have _ := hJ
  exact LusztigBound.exists_longest_of_boundary_eq cs h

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
      cs.length (u * w * u⁻¹) = 2 * cs.length u + cs.length w :=
  hb.exists_parabolic_factorization_of_minimal hD htop hmin

/-- **The canonical simple system of a standard parabolic subgroup `W_K` is `Π_K`.** This
checks the definition of the canonical simple system used in Proposition 4.6. -/
theorem LusztigBound.canonical_simple_system_parabolic {B : Type u} {W : Type v}
    [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (K : Set B) :
    LusztigBound.canonicalSimpleSystem cs (LusztigBound.parabolic cs K) =
      {γ | ∃ i ∈ K, γ = LusztigBound.simpleRoot i} :=
  LusztigBound.canonicalSimpleSystem_parabolic cs K

/-- **Lemma 4.5 of Tang's paper.** For a subgroup `R` of `W` and `w ∈ W`, the set
`N(w) ∩ Ψ⁺_R` is an inversion set of `R`: there is `h ∈ R` such that a positive root `β` of `R`
(a positive root whose reflection lies in `R`) is inverted by `w` iff it is inverted by `h`. (The
paper states it for reflection subgroups; it holds for every subgroup.) -/
theorem LusztigBound.tang_lemma_4_5 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (R : Subgroup W) (w : W) :
    ∃ h ∈ R, ∀ β ∈ LusztigBound.reflectionRoots cs R,
      (LusztigBound.IsInversion cs w β ↔ LusztigBound.IsInversion cs h β) :=
  LusztigBound.exists_inversion_eq_of_subgroup cs R w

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
  have _ := hJ
  exact LusztigBound.isSuffix_of_isSuffix_longest cs hwJ hq h1 h2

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
        LusztigBound.IsSuffix cs z (q * k) :=
  LusztigBound.exists_suffix_factorization cs hJ hq
