/-
The Tits cone and its interior (paper, §2.1): the interior `U°` of the Tits cone consists of
the functionals that are `≤ 0` on only finitely many positive roots (the set `InD` used in the
proof of Theorem 1.5). This is the content of Lemma 2.3 of the paper (a point of `U` lies in `U°`
iff its stabilizer is finite), in the form needed here. As consequences we get Corollary 2.4 and
Lemma 2.5.
-/
import LusztigBound.Defs.TitsCone
import LusztigBound.Ramsey.Theorem15
import LusztigBound.Roots.Dominance

namespace LusztigBound

open Real CoxeterSystem Topology Filter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

attribute [local instance] dualTopology

/-! ### Continuity -/

theorem continuous_dual_coord (i : B) :
    Continuous fun f : Module.Dual ℝ (B →₀ ℝ) => f (simpleRoot i) :=
  (continuous_apply i).comp
    (continuous_induced_dom (f := fun (f : Module.Dual ℝ (B →₀ ℝ)) (i : B) => f (simpleRoot i)))

/-- Evaluation at a vector of `V` is continuous on `V*`. -/
theorem continuous_dual_apply (v : B →₀ ℝ) :
    Continuous fun f : Module.Dual ℝ (B →₀ ℝ) => f v := by
  have h : (fun f : Module.Dual ℝ (B →₀ ℝ) => f v) =
      fun f => ∑ i ∈ v.support, v i * f (simpleRoot i) := by
    funext f
    rw [dual_apply_eq_sum]
    rfl
  rw [h]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_dual_coord i)

/-- A map into `V*` is continuous iff its coordinates are. -/
theorem continuous_dual_iff {X : Type*} [TopologicalSpace X]
    {F : X → Module.Dual ℝ (B →₀ ℝ)} :
    Continuous F ↔ ∀ i, Continuous fun x => F x (simpleRoot i) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

theorem continuous_comp_rho (w : W) :
    Continuous fun f : Module.Dual ℝ (B →₀ ℝ) => f.comp (rho cs w) :=
  continuous_dual_iff.mpr fun i => continuous_dual_apply (rho cs w (simpleRoot i))

/-! ### The closed chamber -/

theorem dual_nonneg_of_nonneg {g : Module.Dual ℝ (B →₀ ℝ)} (hg : ∀ i, 0 ≤ g (simpleRoot i))
    {v : B →₀ ℝ} (hv : Nonneg v) : 0 ≤ g v := by
  rw [dual_apply_eq_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hg i)

theorem dual_nonpos_of_nonpos {g : Module.Dual ℝ (B →₀ ℝ)} (hg : ∀ i, 0 ≤ g (simpleRoot i))
    {v : B →₀ ℝ} (hv : Nonpos v) : g v ≤ 0 := by
  have h := dual_nonneg_of_nonneg hg hv.neg
  rw [map_neg] at h
  linarith

/-- The closure of the dominant chamber is `{f | ⟨f, α_s⟩ ≥ 0 for all s}`. -/
theorem closure_fundChamber :
    closure (fundChamber B) = {f : Module.Dual ℝ (B →₀ ℝ) | ∀ i, 0 ≤ f (simpleRoot i)} := by
  apply Set.Subset.antisymm
  · refine closure_minimal (fun f hf i => (hf i).le) ?_
    have h : {f : Module.Dual ℝ (B →₀ ℝ) | ∀ i, 0 ≤ f (simpleRoot i)} =
        ⋂ i, {f | 0 ≤ f (simpleRoot i)} := by
      ext f
      simp
    rw [h]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_dual_coord i)
  · intro g hg
    have hcont : Continuous fun ε : ℝ => g + ε • (coordSum : Module.Dual ℝ (B →₀ ℝ)) := by
      refine continuous_dual_iff.mpr fun i => ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, coordSum_simpleRoot, smul_eq_mul,
        mul_one]
      exact continuous_const.add continuous_id
    have htend : Tendsto (fun ε : ℝ => g + ε • (coordSum : Module.Dual ℝ (B →₀ ℝ)))
        (𝓝[>] (0 : ℝ)) (𝓝 g) := by
      have h0 := hcont.tendsto 0
      rw [zero_smul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε i
    have hε' : (0 : ℝ) < ε := hε
    simp only [LinearMap.add_apply, LinearMap.smul_apply, coordSum_simpleRoot, smul_eq_mul,
      mul_one]
    linarith [hg i]

/-! ### The Tits cone -/

/-- `f` lies in the Tits cone iff some `w ∈ W` moves it into the closed chamber. -/
theorem mem_titsCone_iff {f : Module.Dual ℝ (B →₀ ℝ)} :
    f ∈ titsCone cs ↔ ∃ w : W, ∀ i, 0 ≤ f (rho cs w (simpleRoot i)) := by
  simp only [titsCone, Set.mem_iUnion, Set.mem_image, closure_fundChamber]
  constructor
  · rintro ⟨w, g, hg, rfl⟩
    refine ⟨w, fun i => ?_⟩
    simp only [dualAct, LinearMap.comp_apply, rho_inv_rho]
    exact hg i
  · rintro ⟨w, hw⟩
    refine ⟨w, f.comp (rho cs w), hw, ?_⟩
    ext v
    simp [dualAct]

/-- A point of the Tits cone is negative on only finitely many positive roots. -/
theorem finite_neg_of_mem_titsCone {f : Module.Dual ℝ (B →₀ ℝ)} (hf : f ∈ titsCone cs) :
    {γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ < 0}.Finite := by
  obtain ⟨w, hw⟩ := (mem_titsCone_iff cs).mp hf
  refine (finite_setOf_isInversion cs w⁻¹).subset ?_
  rintro γ ⟨hγ, hneg⟩
  refine ⟨hγ, (hγ.1.map_rho w⁻¹).nonpos_of_not_nonneg fun hnn => ?_⟩
  have h1 : 0 ≤ (f.comp (rho cs w)) (rho cs w⁻¹ γ) :=
    dual_nonneg_of_nonneg (g := f.comp (rho cs w)) hw hnn
  rw [LinearMap.comp_apply, rho_rho_inv] at h1
  linarith

/-- A functional in `InD` lies in the Tits cone. -/
theorem mem_titsCone_of_inD {f : Module.Dual ℝ (B →₀ ℝ)} (hf : InD cs f) : f ∈ titsCone cs :=
  (mem_titsCone_iff cs).mpr (exists_rho_nonneg_simpleRoot cs hf)

/-- The interior of the Tits cone is contained in `InD`. -/
theorem inD_of_mem_titsConeInterior {f : Module.Dual ℝ (B →₀ ℝ)}
    (hf : f ∈ titsConeInterior cs) : InD cs f := by
  have hcont : Continuous fun ε : ℝ => f - ε • (coordSum : Module.Dual ℝ (B →₀ ℝ)) := by
    refine continuous_dual_iff.mpr fun i => ?_
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, coordSum_simpleRoot, smul_eq_mul,
      mul_one]
    exact continuous_const.sub continuous_id
  have hmem : (fun ε : ℝ => f - ε • (coordSum : Module.Dual ℝ (B →₀ ℝ))) 0 ∈
      interior (titsCone cs) := by
    show f - (0 : ℝ) • (coordSum : Module.Dual ℝ (B →₀ ℝ)) ∈ interior (titsCone cs)
    rw [zero_smul, sub_zero]
    exact hf
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), f - ε • (coordSum : Module.Dual ℝ (B →₀ ℝ)) ∈
      interior (titsCone cs) :=
    hcont.continuousAt.eventually (isOpen_interior.mem_nhds hmem)
  obtain ⟨ε, hε, hεpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hεpos' : (0 : ℝ) < ε := hεpos
  refine (finite_neg_of_mem_titsCone cs (interior_subset hε)).subset ?_
  rintro γ ⟨hγ, hle⟩
  refine ⟨hγ, ?_⟩
  have hpos : 0 < (coordSum : Module.Dual ℝ (B →₀ ℝ)) γ :=
    dual_pos_of_nonneg (fun i => by simp) hγ.2 hγ.1.ne_zero
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  nlinarith

/-! ### Inversion sets determine the element -/

/-- An element of `W` is determined by its inversion set. -/
theorem eq_of_isInversion_iff {u u' : W}
    (h : ∀ γ : B →₀ ℝ, IsInversion cs u γ ↔ IsInversion cs u' γ) : u = u' := by
  have key : ∀ i, ¬cs.IsRightDescent (u' * u⁻¹) i := by
    intro i
    rw [not_isRightDescent_iff_nonneg, rho_mul]
    have hδ : IsRoot cs (rho cs u⁻¹ (simpleRoot i)) := (isRoot_simpleRoot cs i).map_rho _
    rcases hδ.nonneg_or_nonpos with hn | hn
    · have h1 : ¬IsInversion cs u (rho cs u⁻¹ (simpleRoot i)) := by
        rintro ⟨-, h2⟩
        rw [rho_rho_inv] at h2
        exact (isRoot_simpleRoot cs i).not_nonpos_of_nonneg (nonneg_simpleRoot i) h2
      have h3 : ¬IsInversion cs u' (rho cs u⁻¹ (simpleRoot i)) := fun h4 => h1 ((h _).mpr h4)
      exact (hδ.map_rho u').nonneg_of_not_nonpos fun h5 => h3 ⟨⟨hδ, hn⟩, h5⟩
    · have h1 : IsInversion cs u (-(rho cs u⁻¹ (simpleRoot i))) := by
        refine ⟨⟨hδ.neg, hn.neg⟩, ?_⟩
        show Nonpos _
        rw [map_neg, rho_rho_inv]
        exact (nonneg_simpleRoot i).neg
      have h2 : Nonpos (rho cs u' (-(rho cs u⁻¹ (simpleRoot i)))) := ((h _).mp h1).2
      rw [map_neg] at h2
      exact nonpos_neg_iff.mp h2
  have h1 : u' * u⁻¹ = 1 := by
    by_contra hne
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
    exact key i hi
  exact (mul_inv_eq_one.mp h1).symm

/-! ### The interior of the Tits cone -/

/-- The stabilizer of a point of the closed chamber that lies in `InD` is finite. -/
theorem finite_stabilizer_of_inD {g : Module.Dual ℝ (B →₀ ℝ)}
    (hg : ∀ i, 0 ≤ g (simpleRoot i)) (hD : InD cs g) :
    {u : W | g.comp (rho cs u) = g}.Finite := by
  have hF := finite_rootsOn_of_inD cs hD
  refine Set.Finite.of_finite_image (f := fun u : W => {γ : B →₀ ℝ | IsInversion cs u γ})
    (hF.finite_subsets.subset ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩ γ hγ
    have hγ' : IsInversion cs u γ := hγ
    have hu' : g.comp (rho cs u) = g := hu
    have h1 : 0 ≤ g γ := dual_nonneg_of_nonneg hg hγ'.1.2
    have h2 : g γ ≤ 0 := by
      have h3 : g (rho cs u γ) ≤ 0 := dual_nonpos_of_nonpos hg hγ'.2
      have h4 : (g.comp (rho cs u)) γ = g γ := by rw [hu']
      rw [LinearMap.comp_apply] at h4
      linarith
    exact mem_rootsOn_of_apply_eq_zero cs hg hγ'.1.1 (le_antisymm h2 h1)
  · intro u _ u' _ huu'
    refine eq_of_isInversion_iff cs fun γ => ?_
    have h1 : {γ : B →₀ ℝ | IsInversion cs u γ} = {γ : B →₀ ℝ | IsInversion cs u' γ} := huu'
    exact Set.ext_iff.mp h1 γ

/-- Around a point `g` of the closed chamber lying in `InD` there is an open set of functionals
lying in `InD`. The open set is `{h | h (u α_i) > 0 for all u in the stabilizer of g and all i
with g (α_i) > 0}`; each of its points can be moved into the closed chamber by reflections fixing
`g`. -/
theorem exists_isOpen_subset_inD [Finite B] {g : Module.Dual ℝ (B →₀ ℝ)}
    (hg : ∀ i, 0 ≤ g (simpleRoot i)) (hD : InD cs g) :
    ∃ N : Set (Module.Dual ℝ (B →₀ ℝ)), IsOpen N ∧ g ∈ N ∧ ∀ h ∈ N, InD cs h := by
  have hF := finite_rootsOn_of_inD cs hD
  have hT := finite_stabilizer_of_inD cs hg hD
  -- membership in the stabilizer
  have h1T : g.comp (rho cs 1) = g := by
    ext v
    simp
  have hsT : ∀ j, g (simpleRoot j) = 0 → ∀ u : W, g.comp (rho cs u) = g →
      g.comp (rho cs (cs.simple j * u)) = g := by
    intro j hj u hu
    have hfix : ∀ v, g (refl M (simpleRoot j) v) = g v := by
      intro v
      rw [refl_apply, map_sub, map_smul, hj, smul_zero, sub_zero]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, rho_mul, rho_simple, hfix]
    have h2 : (g.comp (rho cs u)) v = g v := by rw [hu]
    exact h2
  refine ⟨⋂ u ∈ {u : W | g.comp (rho cs u) = g}, ⋂ i ∈ {i : B | g (simpleRoot i) ≠ 0},
    {h : Module.Dual ℝ (B →₀ ℝ) | 0 < h (rho cs u (simpleRoot i))}, ?_, ?_, ?_⟩
  · exact hT.isOpen_biInter fun u _ => (Set.toFinite _).isOpen_biInter fun i _ =>
      isOpen_lt continuous_const (continuous_dual_apply _)
  · refine Set.mem_iInter₂.mpr fun u hu => Set.mem_iInter₂.mpr fun i hi => ?_
    have hu' : g.comp (rho cs u) = g := hu
    have hi' : g (simpleRoot i) ≠ 0 := hi
    have h2 : (g.comp (rho cs u)) (simpleRoot i) = g (simpleRoot i) := by rw [hu']
    rw [LinearMap.comp_apply] at h2
    show 0 < g (rho cs u (simpleRoot i))
    rw [h2]
    exact lt_of_le_of_ne (hg i) (Ne.symm hi')
  · -- every point of the open set lies in `InD`
    have key : ∀ (n : ℕ) (h : Module.Dual ℝ (B →₀ ℝ)),
        (∀ u : W, g.comp (rho cs u) = g → ∀ i, g (simpleRoot i) ≠ 0 →
          0 < h (rho cs u (simpleRoot i))) →
        {γ : B →₀ ℝ | γ ∈ rootsOn cs {i | g (simpleRoot i) = 0} ∧ IsPosRoot cs γ ∧
          h γ < 0}.ncard = n → InD cs h := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro h hN hn
      by_cases hJ : ∀ j, g (simpleRoot j) = 0 → 0 ≤ h (simpleRoot j)
      · -- `h` is in the closed chamber and vanishes only on roots supported on `J`
        have hh : ∀ i, 0 ≤ h (simpleRoot i) := by
          intro i
          by_cases hi : g (simpleRoot i) = 0
          · exact hJ i hi
          · have := hN 1 h1T i hi
            rw [rho_one] at this
            exact this.le
        refine hF.subset ?_
        rintro γ ⟨hγ, hle⟩
        have h0 : h γ = 0 := le_antisymm hle (dual_nonneg_of_nonneg hh hγ.2)
        have h2 := mem_rootsOn_of_apply_eq_zero cs hh hγ.1 h0
        refine ⟨h2.1, fun i hi => h2.2 i fun hi' => ?_⟩
        have hi'' : h (simpleRoot i) = 0 := hi'
        have hi₀ : g (simpleRoot i) ≠ 0 := hi
        have := hN 1 h1T i hi₀
        rw [rho_one] at this
        linarith
      · -- reflect in a simple root `α_j`, `j ∈ J`, on which `h` is negative
        obtain ⟨j, hj⟩ := not_forall.mp hJ
        obtain ⟨hjJ, hjneg⟩ := Classical.not_imp.mp hj
        replace hjneg : h (simpleRoot j) < 0 := not_le.mp hjneg
        have hN' : ∀ u : W, g.comp (rho cs u) = g → ∀ i, g (simpleRoot i) ≠ 0 →
            0 < (h.comp (rho cs (cs.simple j))) (rho cs u (simpleRoot i)) := by
          intro u hu i hi
          rw [LinearMap.comp_apply, ← rho_mul]
          exact hN _ (hsT j hjJ u hu) i hi
        have hmemJ : ∀ γ : B →₀ ℝ, γ ∈ rootsOn cs {i | g (simpleRoot i) = 0} →
            refl M (simpleRoot j) γ ∈ rootsOn cs {i | g (simpleRoot i) = 0} := by
          rintro γ ⟨hγ, hγ0⟩
          refine ⟨(isRoot_simpleRoot cs j).map_refl hγ, fun i hi => ?_⟩
          have hij : j ≠ i := by
            rintro rfl
            exact hi hjJ
          rw [refl_apply]
          simp [hγ0 i hi, simpleRoot_apply_of_ne hij]
        have hfin : {γ : B →₀ ℝ | γ ∈ rootsOn cs {i | g (simpleRoot i) = 0} ∧ IsPosRoot cs γ ∧
            h γ < 0}.Finite := hF.subset fun γ hγ => hγ.1
        have hmem : simpleRoot j ∈ {γ : B →₀ ℝ | γ ∈ rootsOn cs {i | g (simpleRoot i) = 0} ∧
            IsPosRoot cs γ ∧ h γ < 0} := by
          refine ⟨⟨isRoot_simpleRoot cs j, fun i hi => ?_⟩, isPosRoot_simpleRoot cs j, hjneg⟩
          have hij : j ≠ i := by
            rintro rfl
            exact hi hjJ
          exact simpleRoot_apply_of_ne hij
        have hmaps : ∀ γ ∈ {γ : B →₀ ℝ | γ ∈ rootsOn cs {i | g (simpleRoot i) = 0} ∧
            IsPosRoot cs γ ∧ (h.comp (rho cs (cs.simple j))) γ < 0},
            refl M (simpleRoot j) γ ∈ {γ : B →₀ ℝ | γ ∈ rootsOn cs {i | g (simpleRoot i) = 0} ∧
              IsPosRoot cs γ ∧ h γ < 0} \ {simpleRoot j} := by
          rintro γ ⟨hγJ, hγ, h2⟩
          rw [LinearMap.comp_apply, rho_simple] at h2
          have hne : γ ≠ simpleRoot j := by
            rintro rfl
            rw [refl_self (bil_simpleRoot_self M j), map_neg] at h2
            linarith
          refine ⟨⟨hmemJ γ hγJ, hγ.refl_simpleRoot hne, h2⟩, fun heq => ?_⟩
          rw [Set.mem_singleton_iff] at heq
          have h3 : γ = -simpleRoot j := by
            rw [← refl_refl (bil_simpleRoot_self M j) γ, heq, refl_self (bil_simpleRoot_self M j)]
          have h4 := hγ.2 j
          rw [h3] at h4
          simp at h4
          linarith
        have hinj : Set.InjOn (refl M (simpleRoot j))
            {γ : B →₀ ℝ | γ ∈ rootsOn cs {i | g (simpleRoot i) = 0} ∧ IsPosRoot cs γ ∧
              (h.comp (rho cs (cs.simple j))) γ < 0} := by
          intro a _ b _ hab
          have := congrArg (refl M (simpleRoot j)) hab
          rwa [refl_refl (bil_simpleRoot_self M j), refl_refl (bil_simpleRoot_self M j)] at this
        have hlt : {γ : B →₀ ℝ | γ ∈ rootsOn cs {i | g (simpleRoot i) = 0} ∧ IsPosRoot cs γ ∧
            (h.comp (rho cs (cs.simple j))) γ < 0}.ncard < n := by
          rw [← hn]
          exact lt_of_le_of_lt
            (Set.ncard_le_ncard_of_injOn _ hmaps hinj (hfin.subset Set.sdiff_subset))
            (Set.ncard_sdiff_singleton_lt_of_mem hmem hfin)
        have hD' := ih _ hlt (h.comp (rho cs (cs.simple j))) hN' rfl
        have hEq : (h.comp (rho cs (cs.simple j))).comp (rho cs (cs.simple j)) = h := by
          refine LinearMap.ext fun v => ?_
          rw [LinearMap.comp_apply, LinearMap.comp_apply, ← rho_mul, cs.simple_mul_simple_self,
            rho_one]
        rw [← hEq]
        exact hD'.comp_rho (cs.simple j)
    intro h hh
    exact key _ h (fun u hu i hi => Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hh u hu) i hi) rfl

/-- **The interior of the Tits cone** (paper, Lemma 2.3, in the form used here): for finite
rank, `f ∈ U°` iff only finitely many positive roots take a value `≤ 0` on `f`. -/
theorem mem_titsConeInterior_iff [Finite B] {f : Module.Dual ℝ (B →₀ ℝ)} :
    f ∈ titsConeInterior cs ↔ InD cs f := by
  refine ⟨inD_of_mem_titsConeInterior cs, fun hf => ?_⟩
  obtain ⟨w, hw⟩ := exists_rho_nonneg_simpleRoot cs hf
  obtain ⟨N, hNopen, hgN, hN⟩ := exists_isOpen_subset_inD cs (g := f.comp (rho cs w)) hw
    (hf.comp_rho w)
  refine mem_interior.mpr ⟨(fun h : Module.Dual ℝ (B →₀ ℝ) => h.comp (rho cs w)) ⁻¹' N, ?_,
    hNopen.preimage (continuous_comp_rho cs w), hgN⟩
  intro h hh
  have h1 : InD cs (h.comp (rho cs w)) := hN _ hh
  have h2 : (h.comp (rho cs w)).comp (rho cs w⁻¹) = h := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, rho_rho_inv]
  rw [← h2]
  exact mem_titsCone_of_inD cs (h1.comp_rho w⁻¹)

/-! ### Corollary 2.4 and Lemma 2.5 -/

/-- **Corollary 2.4.** Every root hyperplane meets the interior of the Tits cone. -/
theorem hyperplane_inter_titsConeInterior_nonempty [Finite B] {α : B →₀ ℝ} (hα : IsRoot cs α) :
    (hyperplane α ∩ titsConeInterior cs).Nonempty := by
  obtain ⟨w, i, rfl⟩ := hα
  have hg : InD cs ((coordSum : Module.Dual ℝ (B →₀ ℝ)) + coordSum.comp (rho cs (cs.simple i))) :=
    (inD_coordSum cs).add ((inD_coordSum cs).comp_rho _)
  refine ⟨_, ?_, (mem_titsConeInterior_iff cs).mpr (hg.comp_rho w⁻¹)⟩
  show (((coordSum : Module.Dual ℝ (B →₀ ℝ)) + coordSum.comp (rho cs (cs.simple i))).comp
    (rho cs w⁻¹)) (rho cs w (simpleRoot i)) = 0
  rw [LinearMap.comp_apply, rho_inv_rho, LinearMap.add_apply, LinearMap.comp_apply,
    rho_simple_simpleRoot, map_neg, coordSum_simpleRoot]
  ring

/-- **Lemma 2.5.** For distinct positive roots `α, β`, the hyperplanes `H_α` and `H_β` meet in
the interior of the Tits cone iff `|B(α, β)| < 1`. -/
theorem hyperplane_inter_nonempty_iff [Finite B] {α β : B →₀ ℝ} (hα : IsPosRoot cs α)
    (hβ : IsPosRoot cs β) (hne : α ≠ β) :
    (hyperplane α ∩ hyperplane β ∩ titsConeInterior cs).Nonempty ↔ |bil M α β| < 1 := by
  constructor
  · rintro ⟨f, ⟨hfα, hfβ⟩, hf⟩
    have hfα' : f α = 0 := hfα
    have hfβ' : f β = 0 := hfβ
    have hD : InD cs f := (mem_titsConeInterior_iff cs).mp hf
    by_contra hge
    rw [not_lt, le_abs] at hge
    rcases hge with hge | hge
    · -- `B(α, β) ≥ 1`: infinitely many roots `x α - y β` vanish on `f`
      have hτ : bil M α (-β) = -bil M α β := by rw [map_neg]
      have hβ1 : bil M (-β) (-β) = 1 := by
        rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, hβ.1.bil_self]
      have hform : ∀ n : ℕ, ((refl M α * refl M (-β)) ^ n) α =
          cheb (bil M α β) (2 * n + 1) • α + cheb (bil M α β) (2 * n) • (-β) := fun n =>
        refl_mul_refl_pow_left hα.1.bil_self hβ1 hτ n
      have hroot : ∀ n : ℕ, IsRoot cs (((refl M α * refl M (-β)) ^ n) α) := fun n =>
        isRoot_pow_refl_mul_refl hα.1 hβ.1.neg hα.1 n
      have hzero : ∀ n : ℕ, f (((refl M α * refl M (-β)) ^ n) α) = 0 := by
        intro n
        rw [hform, map_add, map_smul, map_smul, map_neg, hfα', hfβ']
        simp
      have hinj : Function.Injective fun n : ℕ => ((refl M α * refl M (-β)) ^ n) α := by
        intro n m hnm
        have hnm' : ((refl M α * refl M (-β)) ^ n) α = ((refl M α * refl M (-β)) ^ m) α := hnm
        rw [hform, hform] at hnm'
        -- `a α = b β` with `a = x_n - x_m`, `b = y_n - y_m`
        have hab : (cheb (bil M α β) (2 * n + 1) - cheb (bil M α β) (2 * m + 1)) • α =
            (cheb (bil M α β) (2 * n) - cheb (bil M α β) (2 * m)) • β := by
          have h1 := sub_eq_zero.mpr hnm'
          rw [← sub_eq_zero]
          rw [← h1]
          module
        obtain ⟨a, ha_def⟩ : ∃ a, a = cheb (bil M α β) (2 * n + 1) -
            cheb (bil M α β) (2 * m + 1) := ⟨_, rfl⟩
        obtain ⟨b, hb_def⟩ : ∃ b, b = cheb (bil M α β) (2 * n) - cheb (bil M α β) (2 * m) :=
          ⟨_, rfl⟩
        rw [← ha_def, ← hb_def] at hab
        have h1 := congrArg (fun v => bil M v α) hab
        have h2 := congrArg (fun v => bil M v β) hab
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hα.1.bil_self, hβ.1.bil_self,
          bil_comm M β α, mul_one] at h1 h2
        -- `a = b c` and `a c = b`, hence `a (1 - c²) = 0`
        have ha0 : a = 0 := by
          by_contra ha
          have h3 : a * (1 - bil M α β ^ 2) = 0 := by
            have e : a * (1 - bil M α β ^ 2) = a - (a * bil M α β) * bil M α β := by ring
            rw [e, h2, ← h1, sub_self]
          have hc : bil M α β = 1 := by
            rcases mul_eq_zero.mp h3 with h4 | h4
            · exact absurd h4 ha
            · exact le_antisymm (by nlinarith) hge
          rw [hc, mul_one] at h1
          rw [← h1, ← sub_eq_zero, ← smul_sub] at hab
          rcases smul_eq_zero.mp hab with h5 | h5
          · exact ha h5
          · exact hne (sub_eq_zero.mp h5)
        rw [ha_def] at ha0
        have h6 := (cheb_strictMono hge).injective (sub_eq_zero.mp ha0)
        omega
      have hfin : ({γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ ≤ 0} ∪
          (fun γ => -γ) '' {γ : B →₀ ℝ | IsPosRoot cs γ ∧ f γ ≤ 0}).Finite :=
        hD.union (hD.image _)
      refine Set.infinite_of_injective_forall_mem hinj (fun n => ?_) hfin
      rcases (hroot n).nonneg_or_nonpos with hn | hn
      · exact Or.inl ⟨⟨hroot n, hn⟩, (hzero n).le⟩
      · exact Or.inr ⟨-(((refl M α * refl M (-β)) ^ n) α),
          ⟨⟨(hroot n).neg, hn.neg⟩, by rw [map_neg, hzero n, neg_zero]⟩, neg_neg _⟩
    · -- `B(α, β) ≤ -1`: infinitely many positive roots `x α + y β` vanish on `f`
      have hτ : (1 : ℝ) ≤ -bil M α β := by linarith
      have hτ' : bil M α β = -(-bil M α β) := by ring
      have hform : ∀ n : ℕ, ((refl M α * refl M β) ^ n) α =
          cheb (-bil M α β) (2 * n + 1) • α + cheb (-bil M α β) (2 * n) • β := fun n =>
        refl_mul_refl_pow_left hα.1.bil_self hβ.1.bil_self hτ' n
      have hinj : Function.Injective fun n : ℕ => ((refl M α * refl M β) ^ n) α := by
        have h1 := cheb_combo_injective hτ hα.2 hα.1.ne_zero hβ.2
        intro n m hnm
        apply h1
        have hnm' : ((refl M α * refl M β) ^ n) α = ((refl M α * refl M β) ^ m) α := hnm
        rw [hform, hform] at hnm'
        exact hnm'
      refine Set.infinite_of_injective_forall_mem hinj (fun n => ?_) hD
      refine ⟨⟨isRoot_pow_refl_mul_refl hα.1 hβ.1 hα.1 n, ?_⟩, ?_⟩
      · rw [hform]
        exact Nonneg.add (Nonneg.smul (cheb_nonneg_of_one_le hτ _) hα.2)
          (Nonneg.smul (cheb_nonneg_of_one_le hτ _) hβ.2)
      · rw [hform, map_add, map_smul, map_smul, hfα', hfβ']
        simp
  · intro h
    obtain ⟨f, hf, hfα, hfβ⟩ := exists_inD_of_abs_bil_lt_one cs hα.1 hβ.1 h
    exact ⟨f, ⟨hfα, hfβ⟩, (mem_titsConeInterior_iff cs).mpr hf⟩

end LusztigBound
