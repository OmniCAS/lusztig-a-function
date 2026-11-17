/-
Solution file for `comparator`: the statements of `Challenge/Geometry.lean`, proved by the
development in `LusztigBound/`.
-/
import LusztigBound.Geometry.Theorem31
import LusztigBound.Geometry.Bruhat
import LusztigBound.Bounds.Conjecture
import LusztigBound.Bounds.Example53

universe u v

/-- **Lemma 2.2(1).** The distance between `xC` and `yC`, i.e. the number of hyperplanes in `𝔓`
separating `xC` and `yC`, is `ℓ(y⁻¹ x)`. (The cardinality is taken in `ℕ∞`, so the statement
includes that this set of hyperplanes is finite.) -/
theorem LusztigBound.lemma_2_2_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x y : W) :
    {H : Set (Module.Dual ℝ (B →₀ ℝ)) | ∃ α, LusztigBound.IsPosRoot cs α ∧
      H = LusztigBound.hyperplane α ∧
      LusztigBound.Separates α (LusztigBound.chamber cs x) (LusztigBound.chamber cs y)}.encard =
      cs.length (y⁻¹ * x) :=
  LusztigBound.encard_separating_hyperplanes cs x y

/-- **Lemma 2.2(2).** The only hyperplane (of a positive root `α`) separating `xC` and `x s C` is
`x H_{α_s}`. -/
theorem LusztigBound.lemma_2_2_2 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {α : B →₀ ℝ} (hα : LusztigBound.IsPosRoot cs α) (x : W) (i : B) :
    LusztigBound.Separates α (LusztigBound.chamber cs x)
        (LusztigBound.chamber cs (x * cs.simple i)) ↔
      LusztigBound.hyperplane α =
        LusztigBound.dualAct cs x '' LusztigBound.hyperplane (LusztigBound.simpleRoot i) :=
  LusztigBound.separates_chamber_mul_simple_iff_hyperplane cs hα x i

/-- **Lemma 2.2(3).** The following are equivalent: (a) `x s < x`; (b) `x α_s ∈ Φ⁻`; (c) the
hyperplane `x H_{α_s}` separates `C` and `xC`. -/
theorem LusztigBound.lemma_2_2_3 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (i : B) :
    List.TFAE [cs.IsRightDescent x i,
      LusztigBound.Nonpos (LusztigBound.rho cs x (LusztigBound.simpleRoot i)),
      LusztigBound.Separates (LusztigBound.rho cs x (LusztigBound.simpleRoot i))
        (LusztigBound.fundChamber B) (LusztigBound.chamber cs x)] :=
  LusztigBound.isRightDescent_tfae cs x i

/-- **Lemma 2.3.** Let `f ∈ U`. The stabilizer `Stab_W(f)` is finite if and only if `f ∈ U°`. -/
theorem LusztigBound.lemma_2_3 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) {f : Module.Dual ℝ (B →₀ ℝ)}
    (hf : f ∈ LusztigBound.titsCone cs) :
    {w : W | LusztigBound.dualAct cs w f = f}.Finite ↔ f ∈ LusztigBound.titsConeInterior cs :=
  LusztigBound.finite_stabilizer_iff_mem_titsConeInterior cs hf

/-- **Corollary 2.4.** For any `H ∈ 𝔓`, `H ∩ U° ≠ ∅`. -/
theorem LusztigBound.corollary_2_4 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) {H : Set (Module.Dual ℝ (B →₀ ℝ))}
    (hH : H ∈ LusztigBound.rootHyperplanes cs) :
    (H ∩ LusztigBound.titsConeInterior cs).Nonempty := by
  obtain ⟨α, hα, rfl⟩ := hH
  exact LusztigBound.hyperplane_inter_titsConeInterior_nonempty cs hα.1

/-- **Lemma 2.5.** Let `α ≠ β` be positive roots (so that `H_α ≠ H_β`). Then
`H_α ∩ H_β ∩ U° ≠ ∅` if and only if `|B(α, β)| < 1`. -/
theorem LusztigBound.lemma_2_5 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) {α β : B →₀ ℝ} (hα : LusztigBound.IsPosRoot cs α)
    (hβ : LusztigBound.IsPosRoot cs β) (hne : α ≠ β) :
    (LusztigBound.hyperplane α ∩ LusztigBound.hyperplane β ∩
        LusztigBound.titsConeInterior cs).Nonempty ↔ |LusztigBound.bil M α β| < 1 :=
  LusztigBound.hyperplane_inter_nonempty_iff cs hα hβ hne

/-- **Lemma 2.6.** If `S` is finite, the set
`{c ∈ ℝ | |c| < 1, c = B(α, β) for some α, β ∈ Φ⁺}` is finite. -/
theorem LusztigBound.lemma_2_6 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) :
    {c : ℝ | |c| < 1 ∧ ∃ α β : B →₀ ℝ, LusztigBound.IsPosRoot cs α ∧
      LusztigBound.IsPosRoot cs β ∧ c = LusztigBound.bil M α β}.Finite :=
  LusztigBound.finite_setOf_abs_bil_lt_one cs

/-- **Remark 2.9(1).** A single hyperplane `H ∈ 𝔓` is intersecting. -/
theorem LusztigBound.remark_2_9_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) {H : Set (Module.Dual ℝ (B →₀ ℝ))}
    (hH : H ∈ LusztigBound.rootHyperplanes cs) : LusztigBound.IsIntersecting cs {H} :=
  LusztigBound.isIntersecting_singleton cs hH

/-- **Remark 2.9(2).** If `𝔔` is intersecting, then `w(𝔔) = {wP | P ∈ 𝔔}` is intersecting for any
`w ∈ W`. -/
theorem LusztigBound.remark_2_9_2 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) {𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ)))}
    (h : LusztigBound.IsIntersecting cs 𝔔) (w : W) :
    LusztigBound.IsIntersecting cs ((fun H => LusztigBound.dualAct cs w '' H) '' 𝔔) :=
  LusztigBound.IsIntersecting.image_dualAct cs h w

/-- **Lemma 2.10.** Let `A` be a convex subset of `V*` and `P = H_α` a hyperplane. If
`⟨f₁, α⟩ ⟨f₂, α⟩ ≤ 0` for some `f₁, f₂ ∈ A`, then `P ∩ A ≠ ∅`. -/
theorem LusztigBound.lemma_2_10 {B : Type u} {A : Set (Module.Dual ℝ (B →₀ ℝ))}
    (hA : Convex ℝ A) (α : B →₀ ℝ) {f₁ f₂ : Module.Dual ℝ (B →₀ ℝ)} (h₁ : f₁ ∈ A)
    (h₂ : f₂ ∈ A) (h : f₁ α * f₂ α ≤ 0) : (LusztigBound.hyperplane α ∩ A).Nonempty :=
  LusztigBound.hyperplane_inter_nonempty_of_convex hA α h₁ h₂ h

/-- **Lemma 2.11.** Let `f₁, f₂ ∈ U°` and `P = H_α`, `P' = H_{α'}` with `f₁, f₂ ∉ P ∪ P'`. Assume
(1) `P'` separates `f₁` and `f₂` while `P` does not; (2) there is a point `g ∈ P' ∩ U°` such that
`P` separates `g` and `{f₁, f₂}`. Then `P ∩ P' ∩ U° ≠ ∅`. -/
theorem LusztigBound.lemma_2_11 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) {α α' : B →₀ ℝ} {f₁ f₂ g : Module.Dual ℝ (B →₀ ℝ)}
    (hf₁ : f₁ ∈ LusztigBound.titsConeInterior cs) (hf₂ : f₂ ∈ LusztigBound.titsConeInterior cs)
    (h1 : f₁ α' * f₂ α' < 0) (h1' : 0 < f₁ α * f₂ α) (hg : g ∈ LusztigBound.hyperplane α')
    (hgU : g ∈ LusztigBound.titsConeInterior cs) (h2 : g α * f₁ α < 0) :
    (LusztigBound.hyperplane α ∩ LusztigBound.hyperplane α' ∩
      LusztigBound.titsConeInterior cs).Nonempty :=
  LusztigBound.hyperplane_inter_nonempty_of_separates cs hf₁ hf₂ h1 h1' hg hgU h2

/-- **Lemma 2.12.** Let `P = H_α`, `P' = H_{α'}` and `f₁, f₂, g₁, g₂ ∈ U°`, none of them on
`P ∪ P'`. Suppose (1) `P'` separates `f₁` and `f₂` while `P` does not; (2) `P'` separates `g₁` and
`g₂` while `P` does not; (3) `P` separates `{f₁, f₂}` and `{g₁, g₂}`. Then `P ∩ P' ∩ U° ≠ ∅`. -/
theorem LusztigBound.lemma_2_12 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) {α α' : B →₀ ℝ}
    {f₁ f₂ g₁ g₂ : Module.Dual ℝ (B →₀ ℝ)}
    (hf₁ : f₁ ∈ LusztigBound.titsConeInterior cs) (hf₂ : f₂ ∈ LusztigBound.titsConeInterior cs)
    (hg₁ : g₁ ∈ LusztigBound.titsConeInterior cs) (hg₂ : g₂ ∈ LusztigBound.titsConeInterior cs)
    (h1 : f₁ α' * f₂ α' < 0) (h1' : 0 < f₁ α * f₂ α) (h2 : g₁ α' * g₂ α' < 0)
    (h2' : 0 < g₁ α * g₂ α) (h3 : g₁ α * f₁ α < 0) :
    (LusztigBound.hyperplane α ∩ LusztigBound.hyperplane α' ∩
      LusztigBound.titsConeInterior cs).Nonempty :=
  LusztigBound.hyperplane_inter_nonempty_of_four_points cs hf₁ hf₂ hg₁ hg₂ h1 h1' h2 h2' h3

/-- **Lemma 2.13.** Let `P = H_{α_P}`, `H = H_{α_H}` and `f, g ∉ P ∪ H`. Suppose (1) `f` and `g` lie
on the same side of `H`; (2) `f` and `g` lie on different sides of `P`; (3) `f` and `σ_H f` lie on
different sides of `P`. Then `g` and `σ_H g` lie on the same side of `P`.
(Here `⟨σ_H f, α_P⟩ = ⟨f, σ_H α_P⟩`.) -/
theorem LusztigBound.lemma_2_13 {B : Type u} {M : CoxeterMatrix B} (αP αH : B →₀ ℝ)
    {f g : Module.Dual ℝ (B →₀ ℝ)} (h1 : 0 < f αH * g αH) (h2 : f αP * g αP < 0)
    (h3 : f αP * f (LusztigBound.refl M αH αP) < 0) :
    0 < g αP * g (LusztigBound.refl M αH αP) :=
  LusztigBound.sameSide_refl_of_separates αP αH h1 h2 h3

/-- **Lemma 2.14.** For each `1 ≤ n ≤ p`, the chambers `x_1 C` and `x_n C` lie on the same side of
`H_n`, while `x_n s_{i_n} C` lies on the other side.

Notation of §2.3, for a reduced word `ω = s₀ s₁ ⋯ s_{k-1}` (of `y`) and a set `I = {i_1 < ⋯ < i_p}`
of positions satisfying (1.3), with `i₁ = i_1` the first element of `I` and `i = i_n` any element
of `I`: `x_1 = pathElt cs x ω i₁`, `x_n = pathElt cs x ω i`, `x_n s_{i_n} = pathElt cs x ω (i + 1)`,
`H_n = H_α` for `α = wallRoot cs x ω i`, `e_{n-1} = reflProd cs x ω I i` and
`e_n = reflProd cs x ω I (i + 1)` (see `LusztigBound/Defs/ChamberPath.lean`). -/
theorem LusztigBound.lemma_2_14 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (ω : List B) (hω : cs.IsReduced ω) (I : Finset ℕ)
    (hI : LusztigBound.IsDeletionSequence cs x ω I) {i₁ i : ℕ} (hi₁ : i₁ ∈ I)
    (hmin : ∀ j ∈ I, i₁ ≤ j) (hi : i ∈ I) :
    LusztigBound.SameSide (LusztigBound.wallRoot cs x ω i)
        (LusztigBound.chamber cs (LusztigBound.pathElt cs x ω i₁))
        (LusztigBound.chamber cs (LusztigBound.pathElt cs x ω i)) ∧
      LusztigBound.Separates (LusztigBound.wallRoot cs x ω i)
        (LusztigBound.chamber cs (LusztigBound.pathElt cs x ω i₁))
        (LusztigBound.chamber cs (LusztigBound.pathElt cs x ω (i + 1))) := by
  have _ := hi₁
  exact LusztigBound.sameSide_and_separates_wallRoot cs hω (hmin i hi) (hI.lt_length hi)

/-- **Lemma 2.15.** For each `1 ≤ n ≤ p`, the hyperplane `H_n` separates `x_1 C` and `e_{n-1} C`.
(Notation as in Lemma 2.14.) -/
theorem LusztigBound.lemma_2_15 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (ω : List B) (hω : cs.IsReduced ω) (I : Finset ℕ)
    (hI : LusztigBound.IsDeletionSequence cs x ω I) {i₁ i : ℕ} (hi₁ : i₁ ∈ I)
    (hmin : ∀ j ∈ I, i₁ ≤ j) (hi : i ∈ I) :
    LusztigBound.Separates (LusztigBound.wallRoot cs x ω i)
      (LusztigBound.chamber cs (LusztigBound.pathElt cs x ω i₁))
      (LusztigBound.chamber cs (LusztigBound.reflProd cs x ω I i)) := by
  have _ := hi₁
  exact LusztigBound.separates_wallRoot_reflProd cs hω hI (hmin i hi) hi

/-- **Corollary 2.16.** The two chambers `x_1 C` and `e_n C` lie on the same side of `H_n`.
(Notation as in Lemma 2.14.) -/
theorem LusztigBound.corollary_2_16 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (ω : List B) (hω : cs.IsReduced ω) (I : Finset ℕ)
    (hI : LusztigBound.IsDeletionSequence cs x ω I) {i₁ i : ℕ} (hi₁ : i₁ ∈ I)
    (hmin : ∀ j ∈ I, i₁ ≤ j) (hi : i ∈ I) :
    LusztigBound.SameSide (LusztigBound.wallRoot cs x ω i)
      (LusztigBound.chamber cs (LusztigBound.pathElt cs x ω i₁))
      (LusztigBound.chamber cs (LusztigBound.reflProd cs x ω I (i + 1))) := by
  have _ := hi₁
  exact LusztigBound.sameSide_wallRoot_reflProd_succ cs hω hI (hmin i hi) hi

/-- **Theorem 1.4.** Let `x ∈ W`, let `ω = s₀ s₁ ⋯ s_{k-1}` be a reduced word (of `y`), and let
`I` be a set of positions of `ω` such that condition (1.3) holds for every `i ∈ I`. Then there
exists an intersecting set `𝔔` with `|𝔔| = |I|`. -/
theorem LusztigBound.theorem_1_4 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (x : W) (ω : List B) (hω : cs.IsReduced ω)
    (I : Finset ℕ) (hI : LusztigBound.IsDeletionSequence cs x ω I) :
    ∃ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))),
      LusztigBound.IsIntersecting cs 𝔔 ∧ 𝔔.encard = I.card :=
  LusztigBound.exists_isIntersecting_of_isDeletionSequence cs hω hI

/-- **Theorem 1.5.** For a Coxeter group `(W, S)` of finite rank there is a constant `N` such
that `|𝔔| ≤ N` for every intersecting set `𝔔`. -/
theorem LusztigBound.theorem_1_5 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) :
    ∃ N : ℕ, ∀ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))),
      LusztigBound.IsIntersecting cs 𝔔 → 𝔔.encard ≤ N :=
  LusztigBound.exists_encard_bound_of_isIntersecting cs

/-- **Theorem 3.1.** For each `n = 1, …, p` there exists a subset `𝔔_n ⊆ 𝔓` such that:
**C**(n): `|𝔔_n| = n`; **I**(n): `𝔔_n` is intersecting; **H**(n): `H_n ∈ 𝔔_n`;
**S**(n): `P` separates `x_1 C` and `x_n s_{i_n} C` for any `P ∈ 𝔔_n`;
**U**(n): `P` does not separate `x_1 C` and `e_n C` for any `P ∈ 𝔔_n`.

Here `i = i_n` is the `n`-th element of `I`, i.e. `n` is the number of elements of `I` that are
`≤ i`; the rest of the notation is as in Lemma 2.14. For `i` the last element of `I` this gives
Theorem 1.4. -/
theorem LusztigBound.theorem_3_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (x : W) (ω : List B) (hω : cs.IsReduced ω) (I : Finset ℕ)
    (hI : LusztigBound.IsDeletionSequence cs x ω I) {i₁ i : ℕ} (hi₁ : i₁ ∈ I)
    (hmin : ∀ j ∈ I, i₁ ≤ j) (hi : i ∈ I) :
    ∃ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))),
      𝔔.encard = (I.filter (· ≤ i)).card ∧
      LusztigBound.IsIntersecting cs 𝔔 ∧
      LusztigBound.hyperplane (LusztigBound.wallRoot cs x ω i) ∈ 𝔔 ∧
      (∀ α, LusztigBound.IsPosRoot cs α → LusztigBound.hyperplane α ∈ 𝔔 →
        LusztigBound.Separates α (LusztigBound.chamber cs (LusztigBound.pathElt cs x ω i₁))
          (LusztigBound.chamber cs (LusztigBound.pathElt cs x ω (i + 1)))) ∧
      (∀ α, LusztigBound.IsPosRoot cs α → LusztigBound.hyperplane α ∈ 𝔔 →
        ¬LusztigBound.Separates α (LusztigBound.chamber cs (LusztigBound.pathElt cs x ω i₁))
          (LusztigBound.chamber cs (LusztigBound.reflProd cs x ω I (i + 1)))) := by
  have _ := hi₁
  exact LusztigBound.exists_intersecting_stage cs hω hI hmin hi

/-- **§5.1 (finite type).** If `(W, S)` is of finite type, then `|𝔔| ≤ N(W)` for every
intersecting set `𝔔`; that is, `N'(W) ≤ N(W)`. (The paper derives it from
`|𝔓| = |Φ⁺| = N(W)`; the statement here is the inequality.) Here
`N(W) = N_ℓ(W) = max {ℓ(w_I) | I ⊆ S, W_I finite}` is the number of Conjecture 1.1 for `L = ℓ`. -/
theorem LusztigBound.section_5_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] [Finite W] (cs : CoxeterSystem M W)
    {𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ)))} (h : LusztigBound.IsIntersecting cs 𝔔) :
    𝔔.encard ≤ LusztigBound.nL cs (LusztigBound.WeightFunction.ofLength cs) :=
  LusztigBound.encard_le_nL_of_finite cs h

/-- **Example 5.3.** Let `(W, S)` be the Coxeter group with the Coxeter matrix
`LusztigBound.M53`: `S = {s₁, s₂, s₃, s₄}`, `m(s₁, s₂) = 6`, `m(s₂, s₃) = m(s₂, s₄) = 3`, all other
pairs commuting. Then there is an intersecting set `𝔔` with `|𝔔| = 7` (the set
`{H_{α₁}, H_{β₁}, …, H_{β₆}}` of the paper). The paper compares this with `N(W) = 6`; the value of
`N(W)` is not part of this statement. -/
theorem LusztigBound.example_5_3 {W : Type v} [Group W]
    (cs : CoxeterSystem LusztigBound.M53 W) :
    ∃ 𝔔 : Set (Set (Module.Dual ℝ (Fin 4 →₀ ℝ))),
      LusztigBound.IsIntersecting cs 𝔔 ∧ 𝔔.encard = 7 :=
  LusztigBound.exists_isIntersecting_encard_seven cs

/-- **Lemma A.1.** Suppose `t ∈ T` is a reflection, `u, u' ∈ W`, and `t u > u`. Then `u' t < u'`
if and only if `u' t u < u' u`.

For `w ∈ W` and a reflection `r`, the elements `w` and `w r` are comparable in the Bruhat order,
and `w r < w` means `ℓ(w r) < ℓ(w)`. Each of the three comparisons is of this kind:
`t u = u (u⁻¹ t u)` and `u' t u = (u' u)(u⁻¹ t u)`. -/
theorem LusztigBound.lemma_A_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {t u u' : W} (ht : cs.IsReflection t)
    (h : cs.length u < cs.length (t * u)) :
    cs.length (u' * t) < cs.length u' ↔ cs.length (u' * t * u) < cs.length (u' * u) :=
  LusztigBound.length_mul_refl_mul_lt_iff cs ht h

/-- **Appendix A, (A.1).** For a reduced word `ω = s₀ s₁ ⋯ s_{k-1}` of `y` and a set
`I = {i_1 < ⋯ < i_p}` of positions of `ω`, condition (1.3) (for all `n`) is equivalent to the path
in the Bruhat order

  `x y < x t_{i_1} y < x t_{i_1} t_{i_2} y < ⋯ < x t_{i_1} ⋯ t_{i_p} y`,

where `t_i = s₀ ⋯ s_{i-1} s_i s_{i-1} ⋯ s₀`, so that `x t_{i_1} ⋯ t_{i_n} y` is obtained from `x y`
by omitting the letters of `ω` at the positions `i_1, …, i_n`. Consecutive elements of the path
differ by a reflection, so `<` is the comparison of lengths. -/
theorem LusztigBound.equation_A_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (ω : List B) (hω : cs.IsReduced ω) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < ω.length) :
    LusztigBound.IsDeletionSequence cs x ω I ↔ ∀ i ∈ I,
      cs.length (x * cs.wordProd (LusztigBound.deleteFrom (I.filter (· < i)) 0 ω)) <
        cs.length (x * cs.wordProd (LusztigBound.deleteFrom (I.filter (· ≤ i)) 0 ω)) :=
  LusztigBound.isDeletionSequence_iff_bruhat_path cs hω hI

/-- **Theorem B.1.** Let `ω` be a reduced word of `y` and `I` a deletion sequence, so that
`ξ_I T_{z_I}` is a term of the expansion (1.2) of `T_x T_y`. Then there is a 2-spherical set
`Q ⊆ N(y) ∩ N(z_I)` with `|Q| = |I|`. (In Appendix B every `ξ_s` is regarded as of degree one,
so `|I|` is the degree of `ξ_I`; the coefficient `f_z` of the paper is the sum of the `ξ_I` with
`z_I = z`.) -/
theorem LusztigBound.theorem_B_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (ω : List B) (hω : cs.IsReduced ω) (I : Finset ℕ)
    (hI : LusztigBound.IsDeletionSequence cs x ω I) :
    ∃ Q : Finset (B →₀ ℝ), LusztigBound.TwoSpherical cs Q ∧ Q.card = I.card ∧
      ∀ γ ∈ Q, LusztigBound.IsInversion cs (cs.wordProd ω) γ ∧
        LusztigBound.IsInversion cs (x * cs.wordProd (LusztigBound.deleteFrom I 0 ω)) γ :=
  LusztigBound.exists_twoSpherical_of_isDeletionSequence cs hω hI

/-- **Lemma B.2(1).** The dominance order is `W`-invariant. -/
theorem LusztigBound.lemma_B_2_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {α β : B →₀ ℝ} (h : LusztigBound.Dom cs α β) (w : W) :
    LusztigBound.Dom cs (LusztigBound.rho cs w α) (LusztigBound.rho cs w β) :=
  h.map_rho w

/-- **Lemma B.2(2).** For roots `α, β`: `B(α, β) ≥ 1` if and only if `α` dominates `β` or `β`
dominates `α`. -/
theorem LusztigBound.lemma_B_2_2 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {α β : B →₀ ℝ} (hα : LusztigBound.IsRoot cs α)
    (hβ : LusztigBound.IsRoot cs β) :
    1 ≤ LusztigBound.bil M α β ↔ LusztigBound.Dom cs α β ∨ LusztigBound.Dom cs β α :=
  LusztigBound.one_le_bil_iff_dom hα hβ

/-- **Lemma B.2(3).** Let `β ∈ Φ⁺` and `s ∈ S`. Then `β` dominates `α_s` if and only if
`B(β, α_s) ≥ 1`. -/
theorem LusztigBound.lemma_B_2_3 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : LusztigBound.IsPosRoot cs β) (i : B) :
    LusztigBound.Dom cs β (LusztigBound.simpleRoot i) ↔
      1 ≤ LusztigBound.bil M β (LusztigBound.simpleRoot i) :=
  LusztigBound.dom_simpleRoot_iff hβ i

/-- **Lemma B.3.** If `w ∈ W` and `α, β ∈ N(w)`, then `B(α, β) > -1`. -/
theorem LusztigBound.lemma_B_3 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {w : W} {α β : B →₀ ℝ} (hα : LusztigBound.IsInversion cs w α)
    (hβ : LusztigBound.IsInversion cs w β) : -1 < LusztigBound.bil M α β :=
  LusztigBound.neg_one_lt_bil_of_isInversion hα hβ

/-- **Theorem 4.1** (Ramsey's theorem). For any `l` and `m` there is a number `R(l; m)` such
that for any complete graph on a vertex set `s` with `|s| ≥ R(l; m)` and any colouring `c` of its
edges by at most `m` colours, there is a subset `t ⊆ s` with `|t| = l` all of whose edges have the
same colour. -/
theorem LusztigBound.theorem_4_1 (l m : ℕ) :
    ∃ R : ℕ, ∀ {α : Type u} {κ : Type v} (s : Finset α) (C : Finset κ) (c : α → α → κ),
      C.card ≤ m → (∀ a ∈ s, ∀ b ∈ s, a ≠ b → c a b ∈ C) →
      (∀ a ∈ s, ∀ b ∈ s, c a b = c b a) → R ≤ s.card →
        ∃ t : Finset α, t ⊆ s ∧ t.card = l ∧ ∃ k : κ, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → c a b = k :=
  LusztigBound.exists_ramsey_bound l m
