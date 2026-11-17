/-
Theorem 1.5 of the paper, in root-theoretic form: for a Coxeter system of finite rank the
cardinalities of 2-spherical sets of positive roots are uniformly bounded (paper, §4, with
Lemmas 2.5 and 2.6 of §2.1).
-/
import LusztigBound.Roots.RootSystem
import LusztigBound.Ramsey.Ramsey
import LusztigBound.Ramsey.Gram

namespace LusztigBound

open Real CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Linear functionals on `V` in coordinates -/

/-- A linear functional on `V` in coordinates: `g v = ∑ i, v i * g α_i`. -/
theorem dual_apply_eq_sum (g : Module.Dual ℝ (B →₀ ℝ)) (v : B →₀ ℝ) :
    g v = v.sum fun i a => a * g (simpleRoot i) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh =>
    rw [map_add, hf, hh, Finsupp.sum_add_index'] <;> intros <;> ring
  | single j a =>
    rw [Finsupp.sum_single_index (by simp), simpleRoot, ← smul_eq_mul, ← map_smul,
      Finsupp.smul_single_one]

/-- A linear functional which is positive on the simple roots is positive on every nonzero
vector with nonnegative coordinates. -/
theorem dual_pos_of_nonneg {g : Module.Dual ℝ (B →₀ ℝ)} (hg : ∀ i, 0 < g (simpleRoot i))
    {v : B →₀ ℝ} (hv : Nonneg v) (hv0 : v ≠ 0) : 0 < g v := by
  rw [dual_apply_eq_sum g v, Finsupp.sum]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hv0
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hv j) (hg j).le)
    ⟨i, hi, mul_pos ((hv i).lt_of_ne' (Finsupp.mem_support_iff.mp hi)) (hg i)⟩

/-- The sum of the coordinates, a linear functional on `V`. -/
noncomputable def coordSum : Module.Dual ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun _ => (1 : ℝ)

@[simp] theorem coordSum_simpleRoot (i : B) : coordSum (simpleRoot i) = 1 := by
  simp [coordSum, simpleRoot]

/-! ### Step 1: the interior of the Tits cone -/

/-- `f` lies in the interior of the Tits cone (characterized without topology): only finitely
many positive roots take a value `≤ 0` on `f`. -/
def InD (f : Module.Dual ℝ (B →₀ ℝ)) : Prop :=
  {γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ ≤ 0}.Finite

/-- The coordinate sum is positive on all positive roots. -/
theorem inD_coordSum : InD cs coordSum := by
  have h : {γ : B →₀ ℝ | IsPosRoot cs γ ∧ coordSum γ ≤ 0} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro γ ⟨h1, h2⟩
    exact absurd (dual_pos_of_nonneg (fun i => by simp) h1.2 h1.1.ne_zero) (not_lt.mpr h2)
  rw [InD, h]
  exact Set.finite_empty

variable {cs}

theorem InD.add_smul {f g : Module.Dual ℝ (B →₀ ℝ)} (hf : InD cs f) (hg : InD cs g) {a : ℝ}
    (ha : 0 ≤ a) : InD cs (f + a • g) := by
  refine (Set.Finite.union hf hg).subset ?_
  rintro γ ⟨h1, h2⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  have h3 : 0 < f γ := by
    by_contra h
    exact hcon.1 ⟨h1, not_lt.mp h⟩
  have h4 : 0 < g γ := by
    by_contra h
    exact hcon.2 ⟨h1, not_lt.mp h⟩
  have h5 : 0 < f γ + a * g γ := add_pos_of_pos_of_nonneg h3 (mul_nonneg ha h4.le)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h2
  linarith

theorem InD.add {f g : Module.Dual ℝ (B →₀ ℝ)} (hf : InD cs f) (hg : InD cs g) :
    InD cs (f + g) := by
  simpa using hf.add_smul hg zero_le_one

/-- The interior of the Tits cone is `W`-stable. -/
theorem InD.comp_rho {f : Module.Dual ℝ (B →₀ ℝ)} (hf : InD cs f) (w : W) :
    InD cs (f.comp (rho cs w)) := by
  refine (Set.Finite.union (Set.Finite.image (rho cs w⁻¹) hf)
    (finite_setOf_isInversion cs w)).subset ?_
  rintro γ ⟨h1, h2⟩
  rw [LinearMap.comp_apply] at h2
  rcases (h1.1.map_rho w).nonneg_or_nonpos with h | h
  · exact Or.inl ⟨rho cs w γ, ⟨⟨h1.1.map_rho w, h⟩, h2⟩, rho_inv_rho cs w γ⟩
  · exact Or.inr ⟨h1, h⟩

/-! ### Step 2: Lemma 2.5 -/

/-- Cayley–Hamilton for the product of two reflections on the plane spanned by the two roots:
`r² - (4τ² - 2) r + 1 = 0`. -/
theorem refl_mul_refl_quadratic {γ δ : B →₀ ℝ} {τ : ℝ} (hγ : bil M γ γ = 1)
    (hδ : bil M δ δ = 1) (hγδ : bil M γ δ = -τ) (x y : ℝ) :
    (refl M γ * refl M δ) ((refl M γ * refl M δ) (x • γ + y • δ)) -
        (4 * τ ^ 2 - 2) • (refl M γ * refl M δ) (x • γ + y • δ) + (x • γ + y • δ) = 0 := by
  rw [refl_mul_refl_combo hγ hδ hγδ, refl_mul_refl_combo hγ hδ hγδ]
  module

/-- If `r² - T r + 1` kills `v`, then `(r²)² - (T² - 2) r² + 1` kills `v`. -/
theorem quadratic_sq {r : Module.End ℝ (B →₀ ℝ)} {T : ℝ} {v : B →₀ ℝ}
    (h : r (r v) - T • r v + v = 0) :
    r (r (r (r v))) - (T ^ 2 - 2) • r (r v) + v = 0 := by
  have h1 : r (r v) = T • r v - v := by
    calc r (r v) = (r (r v) - T • r v + v) + (T • r v - v) := by abel
      _ = T • r v - v := by rw [h, zero_add]
  simp only [h1, map_sub, map_smul]
  module

variable (cs)

theorem exists_inD_of_quadratic_nonpos (t : W) {T : ℝ} (hT : T ≤ 0) {γ δ : B →₀ ℝ}
    (hγ : rho cs t (rho cs t γ) - T • rho cs t γ + γ = 0)
    (hδ : rho cs t (rho cs t δ) - T • rho cs t δ + δ = 0) :
    ∃ f : Module.Dual ℝ (B →₀ ℝ), InD cs f ∧ f γ = 0 ∧ f δ = 0 := by
  have key : ∀ v : B →₀ ℝ, rho cs t (rho cs t v) - T • rho cs t v + v = 0 →
      (coordSum + (-T) • coordSum.comp (rho cs t) + coordSum.comp (rho cs (t * t)) :
        Module.Dual ℝ (B →₀ ℝ)) v = 0 := by
    intro v hv
    have h := congrArg coordSum hv
    simp only [map_add, map_sub, map_smul, map_zero, smul_eq_mul] at h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, rho_mul,
      smul_eq_mul]
    linarith
  exact ⟨_, ((inD_coordSum cs).add_smul ((inD_coordSum cs).comp_rho t) (neg_nonneg.mpr hT)).add
    ((inD_coordSum cs).comp_rho (t * t)), key γ hγ, key δ hδ⟩

theorem exists_inD_of_quadratic (n : ℕ) : ∀ (t : W) (T : ℝ), T < 2 → 2 ≤ (2 - T) * 2 ^ n →
    ∀ γ δ : B →₀ ℝ, rho cs t (rho cs t γ) - T • rho cs t γ + γ = 0 →
      rho cs t (rho cs t δ) - T • rho cs t δ + δ = 0 →
      ∃ f : Module.Dual ℝ (B →₀ ℝ), InD cs f ∧ f γ = 0 ∧ f δ = 0 := by
  induction n with
  | zero =>
    intro t T _ hn γ δ hγ hδ
    rw [pow_zero, mul_one] at hn
    exact exists_inD_of_quadratic_nonpos cs t (by linarith) hγ hδ
  | succ n ih =>
    intro t T hT2 hn γ δ hγ hδ
    rcases le_or_gt T 0 with hT | hT
    · exact exists_inD_of_quadratic_nonpos cs t hT hγ hδ
    · refine ih (t * t) (T ^ 2 - 2) (by nlinarith) ?_ γ δ ?_ ?_
      · have h1 : (2 - (T ^ 2 - 2)) * 2 ^ n = (2 - T) * 2 ^ (n + 1) + (2 - T) * T * 2 ^ n := by
          ring
        have h2 : (0 : ℝ) ≤ (2 - T) * T * 2 ^ n :=
          mul_nonneg (mul_nonneg (by linarith) hT.le) (by positivity)
        linarith
      · simp only [rho_mul]
        exact quadratic_sq hγ
      · simp only [rho_mul]
        exact quadratic_sq hδ

/-- **Lemma 2.5** (the direction needed): if `|B(γ, δ)| < 1` for two roots `γ`, `δ`, then the
hyperplanes of `γ` and `δ` meet in the interior of the Tits cone. -/
theorem exists_inD_of_abs_bil_lt_one {γ δ : B →₀ ℝ} (hγ : IsRoot cs γ) (hδ : IsRoot cs δ)
    (h : |bil M γ δ| < 1) :
    ∃ f : Module.Dual ℝ (B →₀ ℝ), InD cs f ∧ f γ = 0 ∧ f δ = 0 := by
  obtain ⟨tγ, htγ⟩ := hγ.exists_rho_eq_refl
  obtain ⟨tδ, htδ⟩ := hδ.exists_rho_eq_refl
  obtain ⟨c, hc⟩ : ∃ c : ℝ, bil M γ δ = c := ⟨_, rfl⟩
  rw [hc] at h
  have hτ : bil M γ δ = -(-c) := by rw [neg_neg, hc]
  have ht : rho cs (tγ * tδ) = refl M γ * refl M δ := by rw [map_mul, htγ, htδ]
  have hc2 : c ^ 2 < 1 := by
    have := abs_lt.mp h
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 ≤ (2 - (4 * (-c) ^ 2 - 2)) * 2 ^ n := by
    have hpos : 0 < 2 - (4 * (-c) ^ 2 - 2) := by nlinarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / (2 - (4 * (-c) ^ 2 - 2))) one_lt_two
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hpos] at hn
    linarith
  refine exists_inD_of_quadratic cs n (tγ * tδ) (4 * (-c) ^ 2 - 2) (by nlinarith) hn γ δ ?_ ?_
  · rw [ht]
    have := refl_mul_refl_quadratic hγ.bil_self hδ.bil_self hτ 1 0
    simpa using this
  · rw [ht]
    have := refl_mul_refl_quadratic hγ.bil_self hδ.bil_self hτ 0 1
    simpa using this

/-! ### Step 3: moving into the closed fundamental chamber -/

theorem exists_rho_nonneg_simpleRoot_aux (n : ℕ) : ∀ f : Module.Dual ℝ (B →₀ ℝ), InD cs f →
    {γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ < 0}.ncard = n →
    ∃ w : W, ∀ i, 0 ≤ f (rho cs w (simpleRoot i)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hn
  by_cases h : ∀ i, 0 ≤ f (simpleRoot i)
  · exact ⟨1, fun i => by simpa using h i⟩
  · obtain ⟨i, hi⟩ := not_forall.mp h
    replace hi : f (simpleRoot i) < 0 := not_le.mp hi
    have hfin : {γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ < 0}.Finite :=
      Set.Finite.subset hf fun γ hγ => ⟨hγ.1, hγ.2.le⟩
    have hmem : simpleRoot i ∈ {γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ < 0} :=
      ⟨isPosRoot_simpleRoot cs i, hi⟩
    have hmaps : ∀ γ ∈ {γ : B →₀ ℝ | IsPosRoot cs γ ∧ (f.comp (rho cs (cs.simple i))) γ < 0},
        refl M (simpleRoot i) γ ∈ {γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ < 0} \ {simpleRoot i} := by
      rintro γ ⟨h1, h2⟩
      rw [LinearMap.comp_apply, rho_simple] at h2
      have hne : γ ≠ simpleRoot i := by
        rintro rfl
        rw [refl_self (bil_simpleRoot_self M i), map_neg] at h2
        linarith
      refine ⟨⟨h1.refl_simpleRoot hne, h2⟩, fun heq => ?_⟩
      rw [Set.mem_singleton_iff] at heq
      have h3 : γ = -simpleRoot i := by
        rw [← refl_refl (bil_simpleRoot_self M i) γ, heq, refl_self (bil_simpleRoot_self M i)]
      have h4 := h1.2 i
      rw [h3] at h4
      simp at h4
      linarith
    have hinj : Set.InjOn (refl M (simpleRoot i))
        {γ : B →₀ ℝ | IsPosRoot cs γ ∧ (f.comp (rho cs (cs.simple i))) γ < 0} := by
      intro a _ b _ hab
      have := congrArg (refl M (simpleRoot i)) hab
      rwa [refl_refl (bil_simpleRoot_self M i), refl_refl (bil_simpleRoot_self M i)] at this
    have hlt : {γ : B →₀ ℝ | IsPosRoot cs γ ∧ (f.comp (rho cs (cs.simple i))) γ < 0}.ncard < n := by
      rw [← hn]
      calc {γ : B →₀ ℝ | IsPosRoot cs γ ∧ (f.comp (rho cs (cs.simple i))) γ < 0}.ncard
          ≤ ({γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ < 0} \ {simpleRoot i}).ncard :=
            Set.ncard_le_ncard_of_injOn _ hmaps hinj (hfin.subset Set.sdiff_subset)
        _ < {γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ < 0}.ncard :=
            Set.ncard_sdiff_singleton_lt_of_mem hmem hfin
    obtain ⟨w', hw'⟩ := ih _ hlt (f.comp (rho cs (cs.simple i))) (hf.comp_rho _) rfl
    exact ⟨cs.simple i * w', fun j => by rw [rho_mul]; exact hw' j⟩

/-- Every point of the interior of the Tits cone can be moved into the closed fundamental
chamber by an element of `W`. -/
theorem exists_rho_nonneg_simpleRoot {f : Module.Dual ℝ (B →₀ ℝ)} (hf : InD cs f) :
    ∃ w : W, ∀ i, 0 ≤ f (rho cs w (simpleRoot i)) :=
  exists_rho_nonneg_simpleRoot_aux cs _ f hf rfl

/-! ### Step 4: roots vanishing at a point of the closed chamber -/

/-- The roots in the span of the simple roots `α_i`, `i ∈ J`. -/
def rootsOn (J : Set B) : Set (B →₀ ℝ) := {γ | IsRoot cs γ ∧ ∀ i, i ∉ J → γ i = 0}

theorem mem_rootsOn_of_apply_eq_zero {g : Module.Dual ℝ (B →₀ ℝ)}
    (hg : ∀ i, 0 ≤ g (simpleRoot i)) {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (h : g γ = 0) :
    γ ∈ rootsOn cs {i | g (simpleRoot i) = 0} := by
  refine ⟨hγ, fun i hi => ?_⟩
  have hi' : g (simpleRoot i) ≠ 0 := hi
  rw [dual_apply_eq_sum g γ, Finsupp.sum] at h
  by_contra hγi
  have hmem : i ∈ γ.support := Finsupp.mem_support_iff.mpr hγi
  rcases hγ.nonneg_or_nonpos with hn | hn
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hn j) (hg j))).mp h i hmem
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact hγi h0
    · exact hi' h0
  · have h0 := (Finset.sum_eq_zero_iff_of_nonpos
      (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hn j) (hg j))).mp h i hmem
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact hγi h0
    · exact hi' h0

theorem apply_eq_zero_of_mem_rootsOn {g : Module.Dual ℝ (B →₀ ℝ)} {γ : B →₀ ℝ}
    (hγ : γ ∈ rootsOn cs {i | g (simpleRoot i) = 0}) : g γ = 0 := by
  rw [dual_apply_eq_sum g γ, Finsupp.sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : g (simpleRoot i) = 0
  · rw [hi, mul_zero]
  · rw [hγ.2 i hi, zero_mul]

theorem finite_rootsOn_of_inD {g : Module.Dual ℝ (B →₀ ℝ)} (hg : InD cs g) :
    (rootsOn cs {i | g (simpleRoot i) = 0}).Finite := by
  refine (Set.Finite.union hg (Set.Finite.image (fun γ => -γ) hg)).subset ?_
  intro γ hγ
  have h0 := apply_eq_zero_of_mem_rootsOn cs hγ
  rcases hγ.1.nonneg_or_nonpos with hn | hn
  · exact Or.inl ⟨⟨hγ.1, hn⟩, h0.le⟩
  · exact Or.inr ⟨-γ, ⟨⟨hγ.1.neg, hn.neg⟩, by rw [map_neg, h0, neg_zero]⟩, neg_neg γ⟩

/-! ### Step 5: finitely many colours (Lemma 2.6) -/

/-- The values `B(γ, δ)` for `γ, δ` in a finite standard parabolic root subsystem. -/
def colours : Set ℝ :=
  ⋃ J ∈ {J : Set B | (rootsOn cs J).Finite},
    (fun p : (B →₀ ℝ) × (B →₀ ℝ) => bil M p.1 p.2) '' (rootsOn cs J ×ˢ rootsOn cs J)

theorem finite_colours [Finite B] : (colours cs).Finite :=
  Set.Finite.biUnion (Set.toFinite _) fun _ hJ => (Set.Finite.prod hJ hJ).image _

/-- **Lemma 2.6**: the values `B(γ, δ)` with `|B(γ, δ)| < 1` lie in a finite set. -/
theorem bil_mem_colours {γ δ : B →₀ ℝ} (hγ : IsRoot cs γ) (hδ : IsRoot cs δ)
    (h : |bil M γ δ| < 1) : bil M γ δ ∈ colours cs := by
  obtain ⟨f, hf, hfγ, hfδ⟩ := exists_inD_of_abs_bil_lt_one cs hγ hδ h
  obtain ⟨w, hw⟩ := exists_rho_nonneg_simpleRoot cs hf
  have hgD : InD cs (f.comp (rho cs w)) := hf.comp_rho w
  have hγ' : rho cs w⁻¹ γ ∈ rootsOn cs {i | (f.comp (rho cs w)) (simpleRoot i) = 0} :=
    mem_rootsOn_of_apply_eq_zero cs hw (hγ.map_rho _)
      (by rw [LinearMap.comp_apply, rho_rho_inv, hfγ])
  have hδ' : rho cs w⁻¹ δ ∈ rootsOn cs {i | (f.comp (rho cs w)) (simpleRoot i) = 0} :=
    mem_rootsOn_of_apply_eq_zero cs hw (hδ.map_rho _)
      (by rw [LinearMap.comp_apply, rho_rho_inv, hfδ])
  exact Set.mem_biUnion (finite_rootsOn_of_inD cs hgD)
    ⟨(rho cs w⁻¹ γ, rho cs w⁻¹ δ), ⟨hγ', hδ'⟩, bil_rho cs w⁻¹ γ δ⟩

/-- **Lemma 2.6.** For finite rank, the set
`{c ∈ ℝ | |c| < 1, c = B(α, β) for some α, β ∈ Φ⁺}` is finite. -/
theorem finite_setOf_abs_bil_lt_one [Finite B] :
    {c : ℝ | |c| < 1 ∧ ∃ α β : B →₀ ℝ, IsPosRoot cs α ∧ IsPosRoot cs β ∧ c = bil M α β}.Finite := by
  refine (finite_colours cs).subset ?_
  rintro c ⟨hc, α, β, hα, hβ, rfl⟩
  exact bil_mem_colours cs hα.1 hβ.1 hc

/-! ### Step 6: Ramsey and Gram -/

/-- **Theorem 1.5** (root-theoretic form). For a Coxeter system of finite rank, the
cardinalities of 2-spherical sets are uniformly bounded. -/
theorem exists_card_bound_of_twoSpherical [Finite B] :
    ∃ K : ℕ, ∀ Q : Finset (B →₀ ℝ), TwoSpherical cs Q → Q.card ≤ K := by
  classical
  obtain ⟨R, hR⟩ := exists_ramsey_bound (Module.finrank ℝ (B →₀ ℝ) + 2)
    (finite_colours cs).toFinset.card
  refine ⟨R, fun Q hQ => ?_⟩
  by_contra hcon
  replace hcon : R < Q.card := not_le.mp hcon
  obtain ⟨t, htQ, htcard, k, hk⟩ := hR Q (finite_colours cs).toFinset (fun γ δ => bil M γ δ)
    le_rfl
    (fun γ hγ δ hδ hne => (Set.Finite.mem_toFinset _).mpr
      (bil_mem_colours cs (hQ.1 γ hγ).1 (hQ.1 δ hδ).1 (hQ.2 γ hγ δ hδ hne)))
    (fun γ _ δ _ => bil_comm M γ δ) hcon.le
  have h1 : 1 < t.card := by rw [htcard]; omega
  obtain ⟨γ, hγ, δ, hδ, hne⟩ := Finset.one_lt_card.mp h1
  have hk1 : k ≠ 1 := by
    have h2 := hQ.2 γ (htQ hγ) δ (htQ hδ) hne
    rw [hk γ hγ δ hδ hne] at h2
    rintro rfl
    rw [abs_one] at h2
    exact lt_irrefl _ h2
  have h3 := card_le_finrank_add_one_of_gram (bil M) hk1 t
    (fun v hv => (hQ.1 v (htQ hv)).1.bil_self) hk
  omega

end LusztigBound
