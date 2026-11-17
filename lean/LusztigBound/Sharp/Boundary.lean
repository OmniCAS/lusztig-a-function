/-
The statements of Proposition 4.6, Proposition 5.1 and Theorem 5.4 of Q. Tang, *Lusztig's sharp
bound for Hecke algebras*, hexagon:2611.00210, and Proposition 5.5 with the equality of cones.

The paper proves these with Dyer's theory of reflection subgroups (Lemma 4.5, Proposition 4.6),
the theorem that finite subgroups lie in conjugates of finite parabolic subgroups
(Proposition 5.1), and the subword property and joins in the weak order (Lemmas 5.2, 5.3,
Theorem 5.4). **Those proofs are not formalized.** Here the statements are obtained in another
way:

* For the element `y` of the paper, `LusztigBound/Sharp/Simple.lean` shows that every boundary
  root of `C(y)` is simple. Then `∂C(y) = Π_K` with `K` the right descent set of `y`
  (`boundary_eq_of_simple`), `C(y) = C(w_K)` (`cone_eq_cone_longest`) and every representative
  of the cone is `p w_K` with `p` minimal in `p W_K` (`exists_factorization_of_cone_eq`). This
  gives the conclusions of Proposition 5.1 (with `d = e`) and of Theorem 5.4 for `C(y)`.
* `Π_K` is the canonical simple system of `W_K` (`canonicalSimpleSystem_parabolic`); this gives
  the conclusion of Proposition 4.6.
* Theorem 5.4 is a statement about an arbitrary cone with `∂C = d Π_J`. It is proved here by
  the induction on `ℓ(d)` of `Simple.lean`, which is simpler in this situation
  (`simple_of_boundary_eq`): no fold roots are needed, because all boundary roots are known.

Lemma 4.5, Lemma 5.2 and Lemma 5.3 of the paper are general lemmas which are not used here and
are not formalized.
-/
import LusztigBound.Sharp.Simple

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Cones with a boundary of simple roots -/

/-- For a right descent `i` of `y`, the simple root `α_i` is a boundary root of `C(y)`: take
`c = s_i` in the definition. -/
theorem simpleRoot_mem_boundary {y : W} {i : B} (hi : cs.IsRightDescent y i) :
    simpleRoot i ∈ boundary cs (cone cs y) := by
  refine ⟨isPosRoot_simpleRoot cs i, cs.simple i, i, ?_, ?_, ?_⟩
  · intro h
    have h1 : cs.length (y * cs.simple i) = cs.length y + cs.length (cs.simple i) := h
    have h2 : cs.length (y * cs.simple i) < cs.length y := hi
    omega
  · rw [cs.simple_mul_simple_self]
    exact one_mem_cone cs y
  · rw [cs.simple_mul_simple_self, one_mul, cs.inv_simple, rho_simple]

/-- If every boundary root of `C(y)` is simple, then `∂C(y) = Π_K`, where `K` is the right
descent set of `y`. -/
theorem boundary_eq_of_simple {y : W}
    (hsimple : ∀ γ ∈ boundary cs (cone cs y), ∃ i, γ = simpleRoot i) :
    boundary cs (cone cs y) = {γ | ∃ i, cs.IsRightDescent y i ∧ γ = simpleRoot i} := by
  ext γ
  constructor
  · intro hγ
    obtain ⟨i, rfl⟩ := hsimple γ hγ
    exact ⟨i, isInversion_simpleRoot_iff.mp (isInversion_of_mem_boundary cs hγ), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact simpleRoot_mem_boundary cs hi

/-- If every boundary root of `C(y)` is simple, then `C(y)` consists of the `c` such that no
right descent of `y` is a right descent of `c⁻¹`. -/
theorem mem_cone_iff_of_simple {y : W}
    (hsimple : ∀ γ ∈ boundary cs (cone cs y), ∃ i, γ = simpleRoot i) {c : W} :
    c ∈ cone cs y ↔ ∀ i ∈ {i : B | cs.IsRightDescent y i}, ¬cs.IsRightDescent c⁻¹ i := by
  rw [mem_cone_iff_boundary, boundary_eq_of_simple cs hsimple]
  constructor
  · intro h i hi hd
    exact h _ ⟨i, hi, rfl⟩ (isInversion_simpleRoot_iff.mpr hd)
  · rintro h γ ⟨i, hi, rfl⟩ hinv
    exact h i hi (isInversion_simpleRoot_iff.mp hinv)

/-- The cone of a longest element `w_K` consists of the `c` such that no `i ∈ K` is a right
descent of `c⁻¹`. -/
theorem mem_cone_longest_iff {K : Set B} {wK : W} (hw : IsLongest cs K wK) {c : W} :
    c ∈ cone cs wK ↔ ∀ i ∈ K, ¬cs.IsRightDescent c⁻¹ i := by
  rw [mem_cone_iff]
  constructor
  · intro h i hi hd
    exact h _ (isInversion_simpleRoot_iff.mpr (hw.isRightDescent hi))
      (isInversion_simpleRoot_iff.mpr hd)
  · intro h γ hγ hinv
    have hγK : γ ∈ parabolicRoots cs K := mem_parabolicRoots_of_isInversion cs hw.1 hγ
    have hnn := nonneg_rho_of_forall_not_isRightDescent cs h hγK hγ.isPosRoot
    exact (hγ.isPosRoot.isRoot.map_rho c⁻¹).not_nonpos_of_nonneg hnn hinv.nonpos

/-- If every boundary root of `C(y)` is simple and `w_K` is the longest element of `W_K`, `K`
the right descent set of `y`, then `C(y) = C(w_K)`. -/
theorem cone_eq_cone_longest {y : W}
    (hsimple : ∀ γ ∈ boundary cs (cone cs y), ∃ i, γ = simpleRoot i) {wK : W}
    (hw : IsLongest cs {i : B | cs.IsRightDescent y i} wK) : cone cs y = cone cs wK := by
  ext c
  rw [mem_cone_iff_of_simple cs hsimple, mem_cone_longest_iff cs hw]

/-- Every `g` with `C(g) = C(y)` is `p w_K` with `p` minimal in `p W_K`, where `K` is the right
descent set of `y`. -/
theorem exists_factorization_of_cone_eq {y g : W} (hg : cone cs g = cone cs y) {wK : W}
    (hw : IsLongest cs {i : B | cs.IsRightDescent y i} wK) :
    ∃ p : W, g = p * wK ∧ (∀ i ∈ {i : B | cs.IsRightDescent y i}, ¬cs.IsRightDescent p i) ∧
      cs.length g = cs.length p + cs.length wK := by
  have hdesc : ∀ i ∈ {i : B | cs.IsRightDescent y i}, cs.IsRightDescent g i := by
    intro i hi
    have hb : simpleRoot i ∈ boundary cs (cone cs g) := by
      rw [hg]
      exact simpleRoot_mem_boundary cs hi
    exact isInversion_simpleRoot_iff.mp (isInversion_of_mem_boundary cs hb)
  have hq : ∀ i ∈ {i : B | cs.IsRightDescent y i}, ¬cs.IsRightDescent (g * wK) i := fun i hi =>
    not_isRightDescent_mul_longest cs hdesc hw hi
  have hlen := length_mul_of_forall_not_isRightDescent cs hq hw.1
  have e : g * wK * wK = g := by rw [mul_assoc, hw.mul_self, mul_one]
  rw [e] at hlen
  exact ⟨g * wK, e.symm, hq, hlen⟩

/-! ### Theorem 5.4: a boundary of the form `d Π_J` consists of simple roots -/

/-- The length computation of the induction: with `I = J ∪ {t}`, `t ∉ J`, and `w_I`, `w_J` the
longest elements, if `y d` has all of `I` as right descents and `c = d (w_I w_J)⁻¹ ∈ C(y)`, then
`ℓ(c) < ℓ(d)`. -/
theorem length_mul_inv_lt {y d : W} {t : B} {I J : Set B} {wI wJ : W}
    (hdC : d ∈ cone cs y) (hdesc : ∀ i ∈ I, cs.IsRightDescent (y * d) i)
    (hwI : IsLongest cs I wI) (hwJ : IsLongest cs J wJ) (hJI : J ⊆ I) (htI : t ∈ I)
    (htJ : t ∉ J) (hcC : d * (wI * wJ)⁻¹ ∈ cone cs y) :
    cs.length (d * (wI * wJ)⁻¹) < cs.length d := by
  have hwJI : wJ ∈ parabolic cs I := parabolic_mono cs hJI hwJ.1
  have huI : wI * wJ ∈ parabolic cs I := (parabolic cs I).mul_mem hwI.1 hwJI
  have hq : ∀ i ∈ I, ¬cs.IsRightDescent (y * d * wI) i := fun i hi =>
    not_isRightDescent_mul_longest cs hdesc hwI hi
  have hx : wI * wJ * wI ∈ parabolic cs I := (parabolic cs I).mul_mem huI hwI.1
  have e1 : y * (d * (wI * wJ)⁻¹) = y * d * wI * (wI * wJ * wI) := by
    have h1 : (wI * wJ)⁻¹ = wJ * wI := by rw [mul_inv_rev, hwI.inv_eq, hwJ.inv_eq]
    have h2 : y * d * wI * (wI * wJ * wI) = y * d * (wI * wI) * (wJ * wI) := by
      simp only [mul_assoc]
    rw [h1, h2, hwI.mul_self, mul_one, mul_assoc]
  have e2 : y * d * wI * wI = y * d := by rw [mul_assoc, hwI.mul_self, mul_one]
  have l1 := length_mul_of_forall_not_isRightDescent cs hq hx
  have l2 := length_mul_of_forall_not_isRightDescent cs hq hwI.1
  rw [e2] at l2
  rw [← e1] at l1
  have l3 : cs.length (y * (d * (wI * wJ)⁻¹)) = cs.length y + cs.length (d * (wI * wJ)⁻¹) :=
    hcC
  have l4 : cs.length (y * d) = cs.length y + cs.length d := hdC
  have l5 := hwI.length_mul hwJI
  have l6 := hwI.length_mul' huI
  have l7 : cs.length wJ < cs.length wI := by
    refine lt_of_le_of_ne (hwI.2 wJ hwJI) fun heq => ?_
    have hlong : IsLongest cs I wJ := ⟨hwJI, fun k hk => (hwI.2 k hk).trans heq.ge⟩
    exact not_isRightDescent_of_mem_parabolic cs hwJ.1 htJ (hlong.isRightDescent htI)
  omega

/-- **Theorem 5.4 of the paper, first assertion.** If `∂C(y) = d Π_J`, then every boundary root
of `C(y)` is a simple root. Induction on `ℓ(d)`: if `d ≠ e`, let `t` be a right descent of `d`
and `I = J ∪ {t}`; then `y d = q w_I`, the element `c = d (w_I w_J)⁻¹` lies in `C(y)`, it is
shorter than `d`, and `∂C(y) = c Π_{J'}` where `Π_{J'} = w_I w_J Π_J`. -/
theorem simple_of_boundary_eq [Finite B] {y : W} :
    ∀ (n : ℕ) (d : W) (J : Set B), cs.length d = n →
      boundary cs (cone cs y) = {γ | ∃ i ∈ J, γ = rho cs d (simpleRoot i)} →
      ∀ γ ∈ boundary cs (cone cs y), ∃ i, γ = simpleRoot i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d J hdn hB γ hγ
  by_cases hd1 : d = 1
  · rw [hB] at hγ
    obtain ⟨i, -, rfl⟩ := hγ
    exact ⟨i, by rw [hd1, rho_one]⟩
  obtain ⟨t, ht⟩ := cs.exists_rightDescent_of_ne_one hd1
  have hmemB : ∀ i ∈ J, rho cs d (simpleRoot i) ∈ boundary cs (cone cs y) := fun i hi => by
    rw [hB]
    exact ⟨i, hi, rfl⟩
  -- `d ∈ C(y)`, by (3.4)
  have hdC : d ∈ cone cs y := by
    rw [mem_cone_iff_boundary]
    intro η hη hinv
    rw [hB] at hη
    obtain ⟨i, -, rfl⟩ := hη
    have h1 := hinv.nonpos
    rw [rho_inv_rho] at h1
    exact (isRoot_simpleRoot cs i).not_nonpos_of_nonneg (nonneg_simpleRoot i) h1
  have htJ : t ∉ J := by
    intro h
    have hpos : IsPosRoot cs (rho cs d (simpleRoot t)) :=
      (isInversion_of_mem_boundary cs (hmemB t h)).isPosRoot
    exact hpos.isRoot.not_nonpos_of_nonneg hpos.nonneg (nonpos_rho_simpleRoot cs ht)
  obtain ⟨I, hIdef⟩ : ∃ I : Set B, ∀ i, i ∈ I ↔ i = t ∨ i ∈ J :=
    ⟨insert t J, fun _ => Set.mem_insert_iff⟩
  have hJI : J ⊆ I := fun i hi => (hIdef i).mpr (Or.inr hi)
  have htI : t ∈ I := (hIdef t).mpr (Or.inl rfl)
  -- every `i ∈ I` is a right descent of `y d`
  have hdesc : ∀ i ∈ I, cs.IsRightDescent (y * d) i := by
    intro i hi
    rcases (hIdef i).mp hi with hit | hiJ
    · rw [hit]
      have h1 := cs.length_mul_le y (d * cs.simple t)
      rw [← mul_assoc] at h1
      have h2 : cs.length (d * cs.simple t) < cs.length d := ht
      have h3 : cs.length (y * d) = cs.length y + cs.length d := hdC
      show cs.length (y * d * cs.simple t) < cs.length (y * d)
      omega
    · have hinv := isInversion_of_mem_boundary cs (hmemB i hiJ)
      rw [isRightDescent_iff_nonpos, rho_mul]
      exact hinv.nonpos
  have hfinI : (parabolic cs I : Set W).Finite :=
    finite_parabolic_of_forall_isRightDescent cs hdesc
  have hfinJ : (parabolic cs J : Set W).Finite := hfinI.subset (parabolic_mono cs hJI)
  obtain ⟨wI, hwI⟩ := exists_isLongest_of_finite cs hfinI
  obtain ⟨wJ, hwJ⟩ := exists_isLongest_of_finite cs hfinJ
  -- `u = w_I w_J` maps `α_i`, `i ∈ J`, to a simple root (opposition, twice)
  have hu : ∀ i ∈ J, ∃ i' ∈ I, rho cs (wI * wJ) (simpleRoot i) = simpleRoot i' := by
    intro i hi
    obtain ⟨i₁, hi₁, e₁⟩ := hwJ.exists_rho_simpleRoot hi
    obtain ⟨i', hi', e'⟩ := hwI.exists_rho_simpleRoot (hJI hi₁)
    exact ⟨i', hi', by rw [rho_mul, e₁, map_neg, e', neg_neg]⟩
  -- `c = d u⁻¹` lies in the cone, by (3.4)
  have hcC : d * (wI * wJ)⁻¹ ∈ cone cs y := by
    rw [mem_cone_iff_boundary]
    intro η hη hinv
    rw [hB] at hη
    obtain ⟨i, hi, rfl⟩ := hη
    obtain ⟨i', -, e'⟩ := hu i hi
    have h1 := hinv.nonpos
    rw [mul_inv_rev, inv_inv, rho_mul, rho_inv_rho, e'] at h1
    exact (isRoot_simpleRoot cs i').not_nonpos_of_nonneg (nonneg_simpleRoot i') h1
  have hlt : cs.length (d * (wI * wJ)⁻¹) < n := by
    rw [← hdn]
    exact length_mul_inv_lt cs hdC hdesc hwI hwJ hJI htI htJ hcC
  -- `∂C(y) = c Π_{J'}`
  have hB' : boundary cs (cone cs y) =
      {γ | ∃ i' ∈ {i' : B | ∃ i ∈ J, rho cs (wI * wJ) (simpleRoot i) = simpleRoot i'},
        γ = rho cs (d * (wI * wJ)⁻¹) (simpleRoot i')} := by
    rw [hB]
    ext η
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨i', -, e'⟩ := hu i hi
      exact ⟨i', ⟨i, hi, e'⟩, by rw [rho_mul, ← e', rho_inv_rho]⟩
    · rintro ⟨i', ⟨i, hi, e'⟩, rfl⟩
      exact ⟨i, hi, by rw [rho_mul, ← e', rho_inv_rho]⟩
  exact ih _ hlt (d * (wI * wJ)⁻¹) _ rfl hB' γ hγ

/-- **Theorem 5.4 of the paper.** Let `C = C(y)` be a continuation cone whose boundary has the
form `∂C = d Π_J`. Then there is `K ⊆ S` with `W_K` finite, with longest element `w_K`, such that
`∂C = Π_K` and `C = C(w_K)`, and every `g` with `C(g) = C` is `p w_K` with `p` minimal in
`p W_K`. (`K` is the right descent set of `y`.) -/
theorem exists_longest_of_boundary_eq [Finite B] {y d : W} {J : Set B}
    (hB : boundary cs (cone cs y) = {γ | ∃ i ∈ J, γ = rho cs d (simpleRoot i)}) :
    ∃ (K : Set B) (wK : W), (parabolic cs K : Set W).Finite ∧ IsLongest cs K wK ∧
      boundary cs (cone cs y) = {γ | ∃ i ∈ K, γ = simpleRoot i} ∧ cone cs y = cone cs wK ∧
      ∀ g : W, cone cs g = cone cs y → ∃ p : W, g = p * wK ∧
        (∀ i ∈ K, ¬cs.IsRightDescent p i) ∧ cs.length g = cs.length p + cs.length wK := by
  have hsimple := simple_of_boundary_eq cs _ d J rfl hB
  have hfin : (parabolic cs {i : B | cs.IsRightDescent y i} : Set W).Finite :=
    finite_parabolic_of_forall_isRightDescent cs (x := y) fun _ hi => hi
  obtain ⟨wK, hw⟩ := exists_isLongest_of_finite cs hfin
  exact ⟨_, wK, hfin, hw, boundary_eq_of_simple cs hsimple, cone_eq_cone_longest cs hsimple hw,
    fun g hg => exists_factorization_of_cone_eq cs hg hw⟩

/-! ### Proposition 4.6: `Π_K` is the canonical simple system of `W_K` -/

/-- The positive roots of the reflection subgroup `W_K` are the positive roots in `W_K Π_K`. -/
theorem mem_reflectionRoots_parabolic_iff {K : Set B} {β : B →₀ ℝ} :
    β ∈ reflectionRoots cs (parabolic cs K) ↔ IsPosRoot cs β ∧ β ∈ parabolicRoots cs K := by
  constructor
  · rintro ⟨hpos, t, ht, hr⟩
    refine ⟨hpos, mem_parabolicRoots_of_isInversion cs ht ⟨hpos, ?_⟩⟩
    show Nonpos (rho cs t β)
    rw [hr, refl_self hpos.isRoot.bil_self]
    exact hpos.nonneg.neg
  · rintro ⟨hpos, u, hu, i, hi, rfl⟩
    refine ⟨hpos, u * cs.simple i * u⁻¹, ?_, rho_conj_simple cs u i⟩
    exact (parabolic cs K).mul_mem ((parabolic cs K).mul_mem hu (simple_mem_parabolic cs hi))
      ((parabolic cs K).inv_mem hu)

/-- **The canonical simple system of a standard parabolic subgroup `W_K` is `Π_K`.** -/
theorem canonicalSimpleSystem_parabolic (K : Set B) :
    canonicalSimpleSystem cs (parabolic cs K) = {γ | ∃ i ∈ K, γ = simpleRoot i} := by
  ext β
  constructor
  · rintro ⟨hβ, huniq⟩
    obtain ⟨hpos, t, ht, hr⟩ := hβ
    -- `t = r_β ≠ 1` has a right descent `i`; then `α_i ∈ N(t) ∩ Ψ⁺`, so `α_i = β`
    have ht1 : t ≠ 1 := by
      rintro rfl
      have h1 : rho cs 1 β = refl M β β := by rw [hr]
      rw [rho_one, refl_self hpos.isRoot.bil_self] at h1
      have h2 : Nonpos β := by
        rw [h1]
        exact hpos.nonneg.neg
      exact hpos.isRoot.not_nonpos_of_nonneg hpos.nonneg h2
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one ht1
    have hinv : IsInversion cs t (simpleRoot i) := isInversion_simpleRoot_iff.mpr hi
    have hiK : simpleRoot i ∈ parabolicRoots cs K := mem_parabolicRoots_of_isInversion cs ht hinv
    have hmem : simpleRoot i ∈ reflectionRoots cs (parabolic cs K) :=
      (mem_reflectionRoots_parabolic_iff cs).mpr ⟨isPosRoot_simpleRoot cs i, hiK⟩
    have he : simpleRoot i = β := huniq t hr _ hmem hinv
    refine ⟨i, ?_, he.symm⟩
    by_contra hni
    have h0 := apply_eq_zero_of_mem_parabolicRoots cs hiK hni
    rw [simpleRoot_apply_self] at h0
    exact one_ne_zero h0
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(mem_reflectionRoots_parabolic_iff cs).mpr
      ⟨isPosRoot_simpleRoot cs i, simpleRoot_mem_parabolicRoots cs hi⟩, ?_⟩
    intro t ht δ hδ hinv
    -- `t = s_i`, and the only positive root which `s_i` makes negative is `α_i`
    have hts : t = cs.simple i := rho_injective cs (by rw [ht, rho_simple])
    subst hts
    by_contra hne
    have h1 : cs.length (cs.simple i) = 1 := cs.length_simple i
    have h2 := ncard_setOf_isInversion cs 1 (cs.simple i) h1
    have h3 : IsInversion cs (cs.simple i) (simpleRoot i) :=
      isInversion_simpleRoot_iff.mpr (by
        show cs.length (cs.simple i * cs.simple i) < cs.length (cs.simple i)
        rw [cs.simple_mul_simple_self, cs.length_one, h1]
        exact Nat.zero_lt_one)
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h2
    have e1 : δ = a := by
      have : δ ∈ {γ : B →₀ ℝ | IsInversion cs (cs.simple i) γ} := hinv
      rw [ha] at this
      exact this
    have e2 : simpleRoot i = a := by
      have : simpleRoot i ∈ {γ : B →₀ ℝ | IsInversion cs (cs.simple i) γ} := h3
      rw [ha] at this
      exact this
    exact hne (e1.trans e2.symm)

/-- **Proposition 4.6 of the paper, for a boundary of simple roots.** If every boundary root of
`C(y)` is simple, then `∂C(y)` is the canonical simple system of the reflection subgroup
`⟨r_γ | γ ∈ ∂C(y)⟩`, and this subgroup is finite. -/
theorem canonicalSimpleSystem_boundary [Finite B] {y : W}
    (hsimple : ∀ γ ∈ boundary cs (cone cs y), ∃ i, γ = simpleRoot i) :
    (Subgroup.closure {t : W | ∃ γ ∈ boundary cs (cone cs y), rho cs t = refl M γ} :
        Set W).Finite ∧
      canonicalSimpleSystem cs
        (Subgroup.closure {t : W | ∃ γ ∈ boundary cs (cone cs y), rho cs t = refl M γ}) =
        boundary cs (cone cs y) := by
  have hB := boundary_eq_of_simple cs hsimple
  -- the reflections of the boundary roots are the `s_i`, `i ∈ K`
  have hgen : {t : W | ∃ γ ∈ boundary cs (cone cs y), rho cs t = refl M γ} =
      cs.simple '' {i : B | cs.IsRightDescent y i} := by
    ext t
    constructor
    · rintro ⟨γ, hγ, hr⟩
      rw [hB] at hγ
      obtain ⟨i, hi, rfl⟩ := hγ
      exact ⟨i, hi, (rho_injective cs (by rw [hr, rho_simple])).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨simpleRoot i, simpleRoot_mem_boundary cs hi, rho_simple cs i⟩
  have hR : Subgroup.closure {t : W | ∃ γ ∈ boundary cs (cone cs y), rho cs t = refl M γ} =
      parabolic cs {i : B | cs.IsRightDescent y i} := by
    rw [hgen]
    rfl
  rw [hR]
  refine ⟨finite_parabolic_of_forall_isRightDescent cs (x := y) fun _ hi => hi, ?_⟩
  rw [canonicalSimpleSystem_parabolic, hB]
  rfl

/-! ### The element `y` of the paper -/

namespace HeckeBasis

open scoped LaurentPolynomial

variable {cs} {L : WeightFunction cs} {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  (hb : HeckeBasis cs L H)

/-- If `D` is a bound and `v^D` occurs in `f_{a,y,y}`, then `f_{a,y,y}` has degree `D` with a
positive leading coefficient. -/
theorem top_of_coeff_ne_zero {D : ℕ} (hD : hb.IsBound D) {a y : W}
    (h : (hb.structConst a y y).coeff (D : ℤ) ≠ 0) : Top (hb.structConst a y y) D :=
  (hb.posLead_structConst a y y).top_of_coeff_ne_zero ((hb.isBound_iff_degLE D).mp hD a y y) h

/-- **The boundary of the element `y` of the paper consists of simple roots.** Let `D` be a
bound, let `v^D` occur in `f_{a,y,y}`, and let `y` have minimal length among the elements with
this property. Then every boundary root of `C(y)` is a simple root. (Lemma 4.4 of the paper and
the induction of `Simple.lean`.) -/
theorem simple_of_mem_boundary_of_minimal [Finite B] {D : ℕ} (hD : hb.IsBound D) {a y : W}
    (htop : (hb.structConst a y y).coeff (D : ℤ) ≠ 0)
    (hmin : ∀ a' y' : W, (hb.structConst a' y' y').coeff (D : ℤ) ≠ 0 →
      cs.length y ≤ cs.length y') :
    ∀ γ ∈ boundary cs (cone cs y), ∃ i, γ = simpleRoot i := fun _ hγ =>
  simple_of_mem_boundary cs (fun _ hγ' => hb.exists_fold_of_mem_boundary hD
    (hb.top_of_coeff_ne_zero hD htop) (fun a' y' h' => hmin a' y' h'.1.ne') hγ') hγ

/-- **Proposition 5.5 of the paper, with the equality of cones.** For the element `y` of the
paper: `y = u w_J`, `C(y) = C(w_J)` and `ℓ(u w_J u⁻¹) = 2 ℓ(u) + ℓ(w_J)`, where `W_J` is finite
with longest element `w_J` and `u` is minimal in `u W_J`. -/
theorem exists_parabolic_factorization_of_minimal [Finite B] {D : ℕ} (hD : hb.IsBound D)
    {a y : W} (htop : (hb.structConst a y y).coeff (D : ℤ) ≠ 0)
    (hmin : ∀ a' y' : W, (hb.structConst a' y' y').coeff (D : ℤ) ≠ 0 →
      cs.length y ≤ cs.length y') :
    ∃ (J : Set B) (u w : W), (parabolic cs J : Set W).Finite ∧ IsLongest cs J w ∧
      (∀ k ∈ parabolic cs J, cs.length (u * k) = cs.length u + cs.length k) ∧
      y = u * w ∧ cone cs y = cone cs w ∧
      cs.length (u * w * u⁻¹) = 2 * cs.length u + cs.length w := by
  have hsimple := hb.simple_of_mem_boundary_of_minimal hD htop hmin
  have hfin : (parabolic cs {i : B | cs.IsRightDescent y i} : Set W).Finite :=
    finite_parabolic_of_forall_isRightDescent cs (x := y) fun _ hi => hi
  obtain ⟨w, hw⟩ := exists_isLongest_of_finite cs hfin
  have hd : ∀ i ∈ {s : B | cs.IsRightDescent y s}, cs.IsRightDescent y i := fun i hi => hi
  have hq : ∀ i ∈ {s : B | cs.IsRightDescent y s}, ¬cs.IsRightDescent (y * w) i := fun i hi =>
    not_isRightDescent_mul_longest cs hd hw hi
  have hadd : ∀ k ∈ parabolic cs {s : B | cs.IsRightDescent y s},
      cs.length (y * w * k) = cs.length (y * w) + cs.length k := fun k hk =>
    length_mul_of_forall_not_isRightDescent cs hq hk
  have hy : y = y * w * w := by rw [mul_assoc, hw.mul_self, mul_one]
  have hcone := cone_eq_cone_longest cs hsimple hw
  -- `u⁻¹ ∈ C(y) = C(w_J)`, where `u = y w_J`
  have hmem : (y * w)⁻¹ ∈ cone cs y := by
    rw [mem_cone_iff_of_simple cs hsimple, inv_inv]
    exact hq
  refine ⟨_, y * w, w, hfin, hw, hadd, hy, hcone, ?_⟩
  have h1 : cs.length (y * (y * w)⁻¹) = cs.length y + cs.length (y * w)⁻¹ := hmem
  have h2 := hadd w hw.1
  have h3 := cs.length_inv (y * w)
  rw [← hy] at h2 ⊢
  omega

/-- **Proposition 5.1 of the paper**, for the element `y` of the paper: `∂C(y) = d Π_J` with
`W_J` finite. Here `d = e` and `J` is the right descent set of `y`. -/
theorem exists_boundary_eq_of_minimal [Finite B] {D : ℕ} (hD : hb.IsBound D) {a y : W}
    (htop : (hb.structConst a y y).coeff (D : ℤ) ≠ 0)
    (hmin : ∀ a' y' : W, (hb.structConst a' y' y').coeff (D : ℤ) ≠ 0 →
      cs.length y ≤ cs.length y') :
    ∃ (J : Set B) (d : W), (parabolic cs J : Set W).Finite ∧
      boundary cs (cone cs y) = {γ | ∃ i ∈ J, γ = rho cs d (simpleRoot i)} := by
  have hsimple := hb.simple_of_mem_boundary_of_minimal hD htop hmin
  refine ⟨{i : B | cs.IsRightDescent y i}, 1,
    finite_parabolic_of_forall_isRightDescent cs (x := y) fun _ hi => hi, ?_⟩
  rw [boundary_eq_of_simple cs hsimple]
  ext γ
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by rw [rho_one]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by rw [rho_one]⟩

end HeckeBasis

end LusztigBound
