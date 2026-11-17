/-
Continuation cones and their boundaries (§3 of Q. Tang, *Lusztig's sharp bound for Hecke
algebras*, hexagon:2611.00210; Lemma 3.1 is due to Parkinson and Yau).

Conventions of the paper: `N(w) = {β ∈ Φ⁺ | w β ∈ Φ⁻}` (here `IsInversion cs w β`) and
`Inv(c) = N(c⁻¹)`. The continuation cone of `w` is
`C(w) = {c | ℓ(wc) = ℓ(w) + ℓ(c)}`, and `c ∈ C(w)` iff `N(w) ∩ Inv(c) = ∅` (3.3).
-/
import LusztigBound.Sharp.Longest
import LusztigBound.Bruhat

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Inversions and the points `pt w` -/

/-- For a root `γ`: the chamber `wC` lies on the negative side of `H_γ` iff `w⁻¹ γ` is
negative. -/
theorem pt_neg_iff {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (w : W) :
    pt cs w γ < 0 ↔ Nonpos (rho cs w⁻¹ γ) := by
  constructor
  · intro h
    by_contra hn
    have hpos := pt_pos cs ((hγ.map_rho w⁻¹).nonneg_of_not_nonpos hn) hγ.ne_zero
    linarith
  · intro h
    exact pt_neg cs h hγ.ne_zero

/-- `γ ∈ N(w)` iff `γ` is a positive root and `w⁻¹C` lies on the negative side of `H_γ`. -/
theorem isInversion_iff_pt {w : W} {γ : B →₀ ℝ} :
    IsInversion cs w γ ↔ IsPosRoot cs γ ∧ pt cs w⁻¹ γ < 0 := by
  constructor
  · intro h
    exact ⟨h.isPosRoot, (pt_neg_iff cs h.isPosRoot.isRoot w⁻¹).mpr (by rw [inv_inv]; exact h.nonpos)⟩
  · rintro ⟨hpos, h⟩
    have := (pt_neg_iff cs hpos.isRoot w⁻¹).mp h
    rw [inv_inv] at this
    exact ⟨hpos, this⟩

theorem pt_one_pos {γ : B →₀ ℝ} (hγ : IsPosRoot cs γ) : 0 < pt cs 1 γ :=
  pt_pos cs (by rw [inv_one, rho_one]; exact hγ.nonneg) hγ.isRoot.ne_zero

/-! ### The length of a product -/

/-- `ℓ(wc) + 2 |N(w) ∩ Inv(c)| = ℓ(w) + ℓ(c)`: a positive root separates `cC` and `w⁻¹C` iff
it separates exactly one of the pairs `(cC, C)` and `(C, w⁻¹C)`. -/
theorem length_mul_add_two_mul (w c : W) :
    cs.length (w * c) +
        2 * {γ : B →₀ ℝ | IsInversion cs w γ ∧ IsInversion cs c⁻¹ γ}.ncard =
      cs.length w + cs.length c := by
  classical
  set Nw : Set (B →₀ ℝ) := {γ | IsInversion cs w γ} with hNw
  set Ic : Set (B →₀ ℝ) := {γ | IsInversion cs c⁻¹ γ} with hIc
  have hNwfin : Nw.Finite := finite_setOf_isInversion cs w
  have hIcfin : Ic.Finite := finite_setOf_isInversion cs c⁻¹
  have hNwcard : Nw.ncard = cs.length w := ncard_setOf_isInversion cs _ w rfl
  have hIccard : Ic.ncard = cs.length c := by
    rw [hIc, ncard_setOf_isInversion cs _ c⁻¹ rfl, cs.length_inv]
  -- the positive roots separating `cC` and `w⁻¹C`
  have hsep : {α : B →₀ ℝ | IsPosRoot cs α ∧
      Separates α (chamber cs c) (chamber cs w⁻¹)} = (Nw \ Ic) ∪ (Ic \ Nw) := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, hNw, hIc]
    constructor
    · rintro ⟨hpos, hs⟩
      have h := (separates_chamber_iff_pt cs hpos.isRoot c w⁻¹).mp hs
      have hc : IsInversion cs c⁻¹ α ↔ pt cs c α < 0 := by
        rw [isInversion_iff_pt, inv_inv]
        exact ⟨fun h => h.2, fun h => ⟨hpos, h⟩⟩
      have hw : IsInversion cs w α ↔ pt cs w⁻¹ α < 0 := by
        rw [isInversion_iff_pt]
        exact ⟨fun h => h.2, fun h => ⟨hpos, h⟩⟩
      rw [hc, hw]
      have h1 := pt_ne_zero cs c hpos.isRoot
      have h2 := pt_ne_zero cs w⁻¹ hpos.isRoot
      rcases lt_or_gt_of_ne h1 with hc' | hc' <;> rcases lt_or_gt_of_ne h2 with hw' | hw'
      · exact absurd h (not_lt.mpr (mul_pos_of_neg_of_neg hc' hw').le)
      · exact Or.inr ⟨hc', not_lt.mpr hw'.le⟩
      · exact Or.inl ⟨hw', not_lt.mpr hc'.le⟩
      · exact absurd h (not_lt.mpr (mul_pos hc' hw').le)
    · rintro (⟨hw, hc⟩ | ⟨hc, hw⟩)
      · have hpos := hw.isPosRoot
        refine ⟨hpos, (separates_chamber_iff_pt cs hpos.isRoot c w⁻¹).mpr ?_⟩
        have hw' := ((isInversion_iff_pt cs).mp hw).2
        have hc' : 0 < pt cs c α := by
          by_contra hn
          have hlt : pt cs c α < 0 := lt_of_le_of_ne (not_lt.mp hn) (pt_ne_zero cs c hpos.isRoot)
          exact hc ((isInversion_iff_pt cs).mpr ⟨hpos, by rw [inv_inv]; exact hlt⟩)
        exact mul_neg_of_pos_of_neg hc' hw'
      · have hpos := hc.isPosRoot
        refine ⟨hpos, (separates_chamber_iff_pt cs hpos.isRoot c w⁻¹).mpr ?_⟩
        have hc' := ((isInversion_iff_pt cs).mp hc).2
        rw [inv_inv] at hc'
        have hw' : 0 < pt cs w⁻¹ α := by
          by_contra hn
          have hlt : pt cs w⁻¹ α < 0 :=
            lt_of_le_of_ne (not_lt.mp hn) (pt_ne_zero cs w⁻¹ hpos.isRoot)
          exact hw ((isInversion_iff_pt cs).mpr ⟨hpos, hlt⟩)
        exact mul_neg_of_neg_of_pos hc' hw'
  have hcard := ncard_separating_roots cs c w⁻¹
  rw [hsep, inv_inv] at hcard
  have hdisj : Disjoint (Nw \ Ic) (Ic \ Nw) := by
    rw [Set.disjoint_left]
    rintro α ⟨h1, _⟩ ⟨_, h2⟩
    exact h2 h1
  rw [Set.ncard_union_eq hdisj (hNwfin.subset Set.sdiff_subset)
    (hIcfin.subset Set.sdiff_subset)] at hcard
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard Nw Ic hNwfin
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard Ic Nw hIcfin
  have h3 : (Ic ∩ Nw).ncard = (Nw ∩ Ic).ncard := by rw [Set.inter_comm]
  have h4 : {γ : B →₀ ℝ | IsInversion cs w γ ∧ IsInversion cs c⁻¹ γ} = Nw ∩ Ic := rfl
  rw [h4]
  omega

/-! ### Continuation cones -/

/-- The continuation cone `C(w) = {c | ℓ(wc) = ℓ(w) + ℓ(c)}`. -/
def cone (w : W) : Set W :=
  {c | cs.length (w * c) = cs.length w + cs.length c}

theorem mem_cone {w c : W} : c ∈ cone cs w ↔ cs.length (w * c) = cs.length w + cs.length c :=
  Iff.rfl

theorem one_mem_cone (w : W) : (1 : W) ∈ cone cs w := by
  rw [mem_cone, mul_one, cs.length_one, add_zero]

/-- (3.3): `c ∈ C(w)` iff `N(w) ∩ Inv(c) = ∅`. -/
theorem mem_cone_iff {w c : W} :
    c ∈ cone cs w ↔ ∀ γ : B →₀ ℝ, IsInversion cs w γ → ¬IsInversion cs c⁻¹ γ := by
  have h := length_mul_add_two_mul cs w c
  have hfin : {γ : B →₀ ℝ | IsInversion cs w γ ∧ IsInversion cs c⁻¹ γ}.Finite :=
    (finite_setOf_isInversion cs w).subset fun γ hγ => hγ.1
  rw [mem_cone]
  constructor
  · intro hlen γ hw hc
    have h0 : {γ : B →₀ ℝ | IsInversion cs w γ ∧ IsInversion cs c⁻¹ γ}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero hfin] at h0
    have : γ ∈ ({γ : B →₀ ℝ | IsInversion cs w γ ∧ IsInversion cs c⁻¹ γ} : Set _) := ⟨hw, hc⟩
    rw [h0] at this
    exact this
  · intro hall
    have h0 : {γ : B →₀ ℝ | IsInversion cs w γ ∧ IsInversion cs c⁻¹ γ} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun γ hγ => hall γ hγ.1 hγ.2
    rw [h0, Set.ncard_empty] at h
    omega

/-- If `x = h d` with `ℓ(x) = ℓ(h) + ℓ(d)` (`d` is an additive right suffix of `x`), then
`N(d) ⊆ N(x)`. -/
theorem isInversion_mul_of_length_add {h d : W}
    (hlen : cs.length (h * d) = cs.length h + cs.length d) {β : B →₀ ℝ}
    (hβ : IsInversion cs d β) : IsInversion cs (h * d) β := by
  have hmem : d ∈ cone cs h := hlen
  rw [mem_cone_iff] at hmem
  refine ⟨hβ.isPosRoot, ?_⟩
  -- `δ = -d β` is a positive root in `Inv(d)`, hence not in `N(h)`
  have hroot : IsRoot cs (rho cs d β) := hβ.isPosRoot.isRoot.map_rho d
  have hδ : IsPosRoot cs (-(rho cs d β)) := ⟨hroot.neg, hβ.nonpos.neg⟩
  have hδinv : IsInversion cs d⁻¹ (-(rho cs d β)) := ⟨hδ, by
    show Nonpos (rho cs d⁻¹ (-(rho cs d β)))
    rw [map_neg, rho_inv_rho]
    exact hβ.isPosRoot.nonneg.neg⟩
  have hnot : ¬IsInversion cs h (-(rho cs d β)) := fun hh => hmem _ hh hδinv
  have hnn : Nonneg (rho cs h (-(rho cs d β))) :=
    (hδ.isRoot.map_rho h).nonneg_of_not_nonpos fun hn => hnot ⟨hδ, hn⟩
  show Nonpos (rho cs (h * d) β)
  rw [rho_mul]
  have h2 : Nonneg (-(rho cs h (rho cs d β))) := by rwa [map_neg] at hnn
  exact nonneg_neg_iff.mp h2

/-- A prefix of an accepted continuation is accepted: if `c s ∈ C(w)` with `c s > c`, then
`c ∈ C(w)`. -/
theorem mem_cone_of_mul_simple_mem {w c : W} {s : B} (hs : ¬cs.IsRightDescent c s)
    (h : c * cs.simple s ∈ cone cs w) : c ∈ cone cs w := by
  rw [mem_cone] at h ⊢
  have h1 := cs.not_isRightDescent_iff.mp hs
  have h2 := cs.length_mul_le w c
  have h3 := cs.length_mul_le (w * c) (cs.simple s)
  rw [cs.length_simple, mul_assoc] at h3
  omega

/-- If `c ∈ C(w)` and `c s > c`, then `c s ∈ C(w)` iff `s` is a right ascent of `w c`. -/
theorem mul_simple_mem_cone_iff {w c : W} {s : B} (hc : c ∈ cone cs w)
    (hs : ¬cs.IsRightDescent c s) :
    c * cs.simple s ∈ cone cs w ↔ ¬cs.IsRightDescent (w * c) s := by
  rw [mem_cone] at hc
  rw [mem_cone, cs.not_isRightDescent_iff, cs.not_isRightDescent_iff.mp hs, ← mul_assoc, hc]
  constructor <;> intro h <;> omega

/-! ### Inversions and left multiplication by a simple reflection -/

/-- (3.1): if `s w < w`, then `N(sw) = N(w) \ {-w⁻¹ α_s}`. Here: `β ∈ N(sw)` iff `β ∈ N(w)` and
`w β ≠ -α_s`. -/
theorem isInversion_simple_mul_iff {w : W} {s : B} (hs : cs.IsLeftDescent w s) {β : B →₀ ℝ} :
    IsInversion cs (cs.simple s * w) β ↔
      IsInversion cs w β ∧ rho cs w β ≠ -simpleRoot s := by
  have hss := refl_refl (M := M) (bil_simpleRoot_self M s)
  constructor
  · intro h
    have hpos := h.isPosRoot
    have hn : Nonpos (refl M (simpleRoot s) (rho cs w β)) := by
      have := h.nonpos
      rwa [rho_mul, rho_simple] at this
    have hroot : IsRoot cs (rho cs w β) := hpos.isRoot.map_rho w
    -- `δ = -(s w β)` is a positive root
    have hδ : IsPosRoot cs (-(refl M (simpleRoot s) (rho cs w β))) :=
      ⟨((isRoot_simpleRoot cs s).map_refl hroot).neg, hn.neg⟩
    refine ⟨⟨hpos, ?_⟩, ?_⟩
    · -- `w β = -s δ`; if `δ ≠ α_s` then `s δ` is positive
      by_cases hδs : -(refl M (simpleRoot s) (rho cs w β)) = simpleRoot s
      · -- then `w β = α_s`, i.e. `β = w⁻¹ α_s`, which is negative since `s w < w`
        exfalso
        have hwβ : rho cs w β = simpleRoot s := by
          have h1 : refl M (simpleRoot s) (rho cs w β) = -simpleRoot s :=
            neg_eq_iff_eq_neg.mp hδs
          have h2 := congrArg (refl M (simpleRoot s)) h1
          rw [hss, map_neg, refl_self (bil_simpleRoot_self M s), neg_neg] at h2
          exact h2
        have hβ : β = rho cs w⁻¹ (simpleRoot s) := by rw [← hwβ, rho_inv_rho]
        have hdesc : cs.IsRightDescent w⁻¹ s := cs.isRightDescent_inv_iff.mpr hs
        have hneg := nonpos_rho_simpleRoot cs hdesc
        rw [← hβ] at hneg
        exact hpos.isRoot.not_nonpos_of_nonneg hpos.nonneg hneg
      · have hpos' := hδ.refl_simpleRoot hδs
        rw [map_neg, hss] at hpos'
        exact nonneg_neg_iff.mp hpos'.nonneg
    · intro hwβ
      rw [hwβ, map_neg, refl_self (bil_simpleRoot_self M s), neg_neg] at hn
      exact (isRoot_simpleRoot cs s).not_nonpos_of_nonneg (nonneg_simpleRoot s) hn
  · rintro ⟨h, hne⟩
    have hpos := h.isPosRoot
    have hroot : IsRoot cs (rho cs w β) := hpos.isRoot.map_rho w
    have hδ : IsPosRoot cs (-(rho cs w β)) := ⟨hroot.neg, h.nonpos.neg⟩
    have hδs : -(rho cs w β) ≠ simpleRoot s := fun e => hne (by rw [← e, neg_neg])
    have hpos' := hδ.refl_simpleRoot hδs
    refine ⟨hpos, ?_⟩
    show Nonpos (rho cs (cs.simple s * w) β)
    rw [rho_mul, rho_simple]
    rw [map_neg] at hpos'
    exact nonneg_neg_iff.mp hpos'.nonneg

/-- The fold root `η = -w⁻¹ α_s` at a left descent `s w < w` is a positive root in `N(w)`. -/
theorem isInversion_neg_rho_inv_simpleRoot {w : W} {s : B} (hs : cs.IsLeftDescent w s) :
    IsInversion cs w (-(rho cs w⁻¹ (simpleRoot s))) := by
  have hdesc : cs.IsRightDescent w⁻¹ s := cs.isRightDescent_inv_iff.mpr hs
  have hneg := nonpos_rho_simpleRoot cs hdesc
  refine ⟨⟨((isRoot_simpleRoot cs s).map_rho w⁻¹).neg, hneg.neg⟩, ?_⟩
  show Nonpos (rho cs w (-(rho cs w⁻¹ (simpleRoot s))))
  rw [map_neg, rho_rho_inv]
  exact (nonneg_simpleRoot s).neg

/-! ### Reflections -/

/-- Two positive roots with the same reflection are equal. -/
theorem eq_of_refl_eq {γ δ : B →₀ ℝ} (hγ : IsPosRoot cs γ) (hδ : IsPosRoot cs δ)
    (h : refl M γ = refl M δ) : γ = δ := by
  have h1 := congrArg (fun f => f γ) h
  simp only [refl_self hγ.isRoot.bil_self, refl_apply] at h1
  -- `-γ = γ - 2 B(δ, γ) δ`, so `γ = B(δ, γ) δ`
  have e1 : (2 * bil M δ γ) • δ = (2 : ℝ) • γ := by
    have h' : γ - (2 * bil M δ γ) • δ = -γ := h1.symm
    rw [sub_eq_iff_eq_add] at h'
    rw [two_smul]
    calc (2 * bil M δ γ) • δ = -(-γ) + (-γ + (2 * bil M δ γ) • δ) := by abel
      _ = -(-γ) + γ := by rw [← h']
      _ = γ + γ := by rw [neg_neg]
  have h2 : ∃ b : ℝ, γ = b • δ := by
    refine ⟨bil M δ γ, ?_⟩
    have h3 : (2 : ℝ) • γ = (2 : ℝ) • (bil M δ γ • δ) := by rw [← e1, smul_smul]
    exact smul_right_injective _ (two_ne_zero) h3
  obtain ⟨b, hb⟩ := h2
  -- norms: `b² = 1`
  have h4 : b * b = 1 := by
    have h5 := hγ.isRoot.bil_self
    rw [hb] at h5
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, hδ.isRoot.bil_self, mul_one]
      using h5
  rcases mul_self_eq_one_iff.mp h4 with h6 | h6
  · rw [hb, h6, one_smul]
  · exfalso
    rw [h6, neg_one_smul] at hb
    have hn : Nonpos γ := by
      rw [hb]
      exact hδ.nonneg.neg
    exact hγ.isRoot.not_nonpos_of_nonneg hγ.nonneg hn

/-! ### The boundary of a cone -/

/-- The boundary `∂C` of a set `C ⊆ W` (paper, §3): the positive roots `γ` for which there are
`c ∉ C` and `s ∈ S` with `c s ∈ C` and `r_γ c = c s`, i.e. `r_γ = c s c⁻¹`. -/
def boundary (C : Set W) : Set (B →₀ ℝ) :=
  {γ | IsPosRoot cs γ ∧ ∃ (c : W) (s : B), c ∉ C ∧ c * cs.simple s ∈ C ∧
    rho cs (c * cs.simple s * c⁻¹) = refl M γ}

/-- The pair `(c, s)` of the definition of a boundary root of `C(w)`: `c s < c`, `γ = -c α_s`,
and `N(w) ∩ Inv(c) = {γ}`. -/
theorem boundary_witness {w c : W} {s : B} {γ : B →₀ ℝ} (hγ : IsPosRoot cs γ)
    (hc : c ∉ cone cs w) (hcs : c * cs.simple s ∈ cone cs w)
    (hr : rho cs (c * cs.simple s * c⁻¹) = refl M γ) :
    cs.IsRightDescent c s ∧ γ = -(rho cs c (simpleRoot s)) ∧
      ∀ β : B →₀ ℝ, IsInversion cs w β ∧ IsInversion cs c⁻¹ β ↔ β = γ := by
  -- `c s < c`
  have hdesc : cs.IsRightDescent c s := by
    by_contra hnd
    exact hc (mem_cone_of_mul_simple_mem cs hnd hcs)
  have hneg := nonpos_rho_simpleRoot cs hdesc
  have hroot : IsRoot cs (rho cs c (simpleRoot s)) := (isRoot_simpleRoot cs s).map_rho c
  have hγ' : IsPosRoot cs (-(rho cs c (simpleRoot s))) := ⟨hroot.neg, hneg.neg⟩
  -- the reflection of `-c α_s` is `c s c⁻¹`
  have hrefl : rho cs (c * cs.simple s * c⁻¹) = refl M (-(rho cs c (simpleRoot s))) := by
    rw [refl_neg]
    refine LinearMap.ext fun v => ?_
    rw [rho_mul, rho_mul, rho_simple, refl_apply, refl_apply, map_sub, map_smul, rho_rho_inv,
      bil_rho_left]
  have hγeq : γ = -(rho cs c (simpleRoot s)) := eq_of_refl_eq cs hγ hγ' (by rw [← hr, hrefl])
  refine ⟨hdesc, hγeq, fun β => ?_⟩
  -- `Inv(cs) = Inv(c) \ {γ}`: left descent `s` of `c⁻¹`
  have hleft : cs.IsLeftDescent c⁻¹ s := cs.isLeftDescent_inv_iff.mpr hdesc
  have hinv : ∀ β : B →₀ ℝ, IsInversion cs (c * cs.simple s)⁻¹ β ↔
      IsInversion cs c⁻¹ β ∧ β ≠ γ := by
    intro β
    rw [mul_inv_rev, cs.inv_simple, isInversion_simple_mul_iff cs hleft]
    refine and_congr_right fun _ => ?_
    rw [hγeq]
    constructor
    · intro hne e
      apply hne
      rw [e, map_neg, rho_inv_rho]
    · intro hne e
      apply hne
      have := congrArg (rho cs c) e
      rw [rho_rho_inv, map_neg] at this
      rw [this]
  have hcs' := (mem_cone_iff cs).mp hcs
  have hc' : ¬∀ β : B →₀ ℝ, IsInversion cs w β → ¬IsInversion cs c⁻¹ β :=
    fun h => hc ((mem_cone_iff cs).mpr h)
  push Not at hc'
  obtain ⟨β₀, hβ₀w, hβ₀c⟩ := hc'
  have hβ₀ : β₀ = γ := by
    by_contra hne
    exact hcs' β₀ hβ₀w ((hinv β₀).mpr ⟨hβ₀c, hne⟩)
  constructor
  · rintro ⟨hw, hcβ⟩
    by_contra hne
    exact hcs' β hw ((hinv β).mpr ⟨hcβ, hne⟩)
  · rintro rfl
    rw [← hβ₀]
    exact ⟨hβ₀w, hβ₀c⟩

/-- **Lemma 3.1(i).** For a boundary root `γ` of a cone `C` there is a single `c_γ` such that
`N(w) ∩ Inv(c_γ) = {γ}` for every `w` with `C(w) = C`. -/
theorem exists_witness_of_mem_boundary {C : Set W} {γ : B →₀ ℝ} (hγ : γ ∈ boundary cs C) :
    ∃ cγ : W, ∀ w : W, cone cs w = C →
      ∀ β : B →₀ ℝ, IsInversion cs w β ∧ IsInversion cs cγ⁻¹ β ↔ β = γ := by
  obtain ⟨hpos, c, s, hc, hcs, hr⟩ := hγ
  refine ⟨c, fun w hw β => ?_⟩
  subst hw
  exact (boundary_witness cs hpos hc hcs hr).2.2 β

/-- **Lemma 3.1(i).** The boundary roots of `C(w)` are inversions of `w`. -/
theorem isInversion_of_mem_boundary {w : W} {γ : B →₀ ℝ} (hγ : γ ∈ boundary cs (cone cs w)) :
    IsInversion cs w γ := by
  obtain ⟨cγ, h⟩ := exists_witness_of_mem_boundary cs hγ
  exact ((h w rfl γ).mpr rfl).1

/-- **Lemma 3.1(ii).** For a boundary root `γ` of `C(w)` with reflection `t = r_γ`,
`ℓ(w r_γ) = ℓ(w) - 1`. -/
theorem length_mul_refl_of_mem_boundary {w t : W} {γ : B →₀ ℝ}
    (hγ : γ ∈ boundary cs (cone cs w)) (ht : rho cs t = refl M γ) :
    cs.length (w * t) + 1 = cs.length w := by
  have hinv := isInversion_of_mem_boundary cs hγ
  obtain ⟨hpos, c, s, hc, hcs, hr⟩ := hγ
  have hlt : cs.length (w * t) < cs.length w :=
    (length_mul_refl_lt_iff cs hpos ht w).mpr hinv.nonpos
  have hdesc := (boundary_witness cs hpos hc hcs hr).1
  -- `t c = c s`, since both have the same image under the faithful representation
  have htc : t * c = c * cs.simple s := by
    have h1 : rho cs t = rho cs (c * cs.simple s * c⁻¹) := by rw [ht, hr]
    have h2 := rho_injective cs h1
    rw [h2]
    group
  rw [mem_cone] at hcs
  have h1 := cs.length_mul_le (w * t) c
  rw [mul_assoc, htc] at h1
  have h2 := cs.isRightDescent_iff.mp hdesc
  omega

/-- **Lemma 3.1(iii)**, (3.4): `C(w) = {c | c⁻¹ γ > 0 for every boundary root γ}`. -/
theorem mem_cone_iff_boundary {w c : W} :
    c ∈ cone cs w ↔ ∀ γ ∈ boundary cs (cone cs w), ¬IsInversion cs c⁻¹ γ := by
  constructor
  · intro hc γ hγ
    exact (mem_cone_iff cs).mp hc γ (isInversion_of_mem_boundary cs hγ)
  · intro hall
    by_contra hc
    -- along a reduced word of `c`, take the first prefix which is not in the cone
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced c
    have key : ∀ (ω : List B), cs.IsReduced ω → cs.wordProd ω ∉ cone cs w →
        ∃ γ ∈ boundary cs (cone cs w), IsInversion cs (cs.wordProd ω)⁻¹ γ := by
      intro ω
      induction ω using List.reverseRecOn with
      | nil =>
        intro _ h
        rw [cs.wordProd_nil] at h
        exact absurd (one_mem_cone cs w) h
      | append_singleton ω s ih =>
        intro hω hnot
        have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
        have hlen1 : cs.length (cs.wordProd (ω ++ [s])) = (ω ++ [s]).length := hω
        have hlen2 : cs.length (cs.wordProd ω) = ω.length := hω'
        have hprod : cs.wordProd (ω ++ [s]) = cs.wordProd ω * cs.simple s := by
          rw [cs.wordProd_append, cs.wordProd_singleton]
        have hadd : cs.length (cs.wordProd ω * cs.simple s) =
            cs.length (cs.wordProd ω) + cs.length (cs.simple s) := by
          rw [← hprod, hlen1, hlen2, cs.length_simple]
          simp
        by_cases hmem : cs.wordProd ω ∈ cone cs w
        · -- `b = b' s` with `b' ∈ C`, `b ∉ C`: the root `-b α_s` is a boundary root
          set b := cs.wordProd ω * cs.simple s with hb
          have hbs : b * cs.simple s = cs.wordProd ω := by
            rw [hb, mul_assoc, cs.simple_mul_simple_self, mul_one]
          have hdesc : cs.IsRightDescent b s := by
            show cs.length (b * cs.simple s) < cs.length b
            rw [hbs, hb, hadd, cs.length_simple]
            exact Nat.lt_succ_self _
          have hneg := nonpos_rho_simpleRoot cs hdesc
          have hroot : IsRoot cs (rho cs b (simpleRoot s)) := (isRoot_simpleRoot cs s).map_rho b
          have hγ : IsPosRoot cs (-(rho cs b (simpleRoot s))) := ⟨hroot.neg, hneg.neg⟩
          have hrefl : rho cs (b * cs.simple s * b⁻¹) = refl M (-(rho cs b (simpleRoot s))) := by
            rw [refl_neg]
            refine LinearMap.ext fun v => ?_
            rw [rho_mul, rho_mul, rho_simple, refl_apply, refl_apply, map_sub, map_smul,
              rho_rho_inv, bil_rho_left]
          have hbnot : b ∉ cone cs w := by rwa [hprod] at hnot
          have hbd : -(rho cs b (simpleRoot s)) ∈ boundary cs (cone cs w) :=
            ⟨hγ, b, s, hbnot, by rw [hbs]; exact hmem, hrefl⟩
          refine ⟨_, hbd, ?_⟩
          rw [hprod]
          refine ⟨hγ, ?_⟩
          show Nonpos (rho cs b⁻¹ (-(rho cs b (simpleRoot s))))
          rw [map_neg, rho_inv_rho]
          exact (nonneg_simpleRoot s).neg
        · -- the prefix is already outside: its boundary root is inverted by `c⁻¹` as well
          obtain ⟨γ, hγ, hinv⟩ := ih hω' hmem
          refine ⟨γ, hγ, ?_⟩
          rw [hprod, mul_inv_rev, cs.inv_simple]
          refine isInversion_mul_of_length_add cs ?_ hinv
          rw [cs.length_simple, cs.length_inv, ← cs.inv_simple s, ← mul_inv_rev, cs.length_inv,
            hadd, cs.length_simple]
          ring
    obtain ⟨γ, hγ, hinv⟩ := key ω hω hc
    exact hall γ hγ hinv

end LusztigBound
