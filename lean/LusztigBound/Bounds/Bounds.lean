/-
The explicit bound of the paper and the numbers `N'(W)`, `N_L(W)`:

* `N'(W) = max |𝔔|` is well defined, and `N'(W) · L_m` is a bound: Theorem 1.3 with the
  constant `N'_L(W) = N'(W) L_m` of §1.2;
* every bound is at least `N_L(W)`, hence `N(W) ≤ N'(W)` (§5);
* for a finite Coxeter group `N_L(W)` is a bound (Lusztig, Lemma 13.3: Conjecture 1.1 in the
  finite case), and `N'(W) = N(W)`;
* conjugate simple reflections have the same weight (Appendix A: `L'` is well defined).
-/
import LusztigBound.Defs.Bound
import LusztigBound.Bounds.Main
import LusztigBound.Geometry.Intersecting
import LusztigBound.Bounds.Parabolic
import LusztigBound.Reduction.Expansion
import LusztigBound.Reduction.HeckeExistence

namespace LusztigBound

open scoped LaurentPolynomial

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### `N'(W)` is a maximum -/

theorem isIntersecting_empty :
    IsIntersecting cs (∅ : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) :=
  ⟨Set.empty_subset _, fun _ h => absurd h (Set.notMem_empty _)⟩

theorem zero_mem_intersectingCards : 0 ∈ intersectingCards cs :=
  ⟨∅, isIntersecting_empty cs, by simp⟩

theorem bddAbove_intersectingCards [Finite B] : BddAbove (intersectingCards cs) := by
  obtain ⟨K, hK⟩ := exists_encard_bound_of_isIntersecting cs
  refine ⟨K, ?_⟩
  rintro n ⟨𝔔, h𝔔, hn⟩
  have h := hK 𝔔 h𝔔
  rw [hn] at h
  exact_mod_cast h

/-- For a Coxeter group of finite rank, `N'(W)` is the greatest cardinality of an intersecting
set. -/
theorem isGreatest_nPrime [Finite B] : IsGreatest (intersectingCards cs) (nPrime cs) :=
  ⟨Nat.sSup_mem ⟨0, zero_mem_intersectingCards cs⟩ (bddAbove_intersectingCards cs),
    fun _ hn => le_csSup (bddAbove_intersectingCards cs) hn⟩

/-- Every intersecting set has at most `N'(W)` elements. -/
theorem encard_le_nPrime [Finite B] {𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ)))}
    (h𝔔 : IsIntersecting cs 𝔔) : 𝔔.encard ≤ nPrime cs := by
  obtain ⟨K, hK⟩ := exists_encard_bound_of_isIntersecting cs
  have hfin : 𝔔.encard ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top K) (hK 𝔔 h𝔔)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn]
  exact_mod_cast (isGreatest_nPrime cs).2 ⟨𝔔, h𝔔, hn.symm⟩

/-- Some intersecting set has exactly `N'(W)` elements. -/
theorem exists_isIntersecting_encard_eq_nPrime [Finite B] :
    ∃ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))), IsIntersecting cs 𝔔 ∧ 𝔔.encard = nPrime cs :=
  (isGreatest_nPrime cs).1

/-! ### Theorem 1.3 with the constant of the paper -/

/-- **Theorem 1.3 with its constant** (paper, §1.2): `N'_L(W) = N'(W) L_m` is a bound, where
`L_m = max {L(s) | s ∈ S}`. Stated for any `m` with `L(s) ≤ m` for all `s ∈ S`. -/
theorem HeckeBasis.isBound_nPrime_mul [Finite B] {cs : CoxeterSystem M W}
    {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H)
    {m : ℕ} (hm : ∀ i : B, L (cs.simple i) ≤ m) : hb.IsBound (nPrime cs * m) :=
  hb.isBound_of_path_bound hm fun ω x z p hω hp => by
    obtain ⟨𝔔, h𝔔, hcard⟩ := exists_isIntersecting_of_path cs hω hp
    have h := encard_le_nPrime cs h𝔔
    rw [hcard] at h
    exact_mod_cast h

/-! ### Weights of sets of positions, and the top coefficient of `ξ_I` -/

/-- The weight `∑_{i ∈ I} L(s_i)` of a set `I` of positions of the word `ω = s₀ s₁ ⋯`. -/
def WeightFunction.posWeight {cs : CoxeterSystem M W} (L : WeightFunction cs) (ω : List B)
    (I : Finset ℕ) : ℕ :=
  ∑ i ∈ I, (ω[i]?).elim 0 fun s => L (cs.simple s)

variable {cs}

/-- `ξ_I` is monic of degree `∑_{i ∈ I} L(s_i)` in `v`. -/
theorem WeightFunction.coeff_xiProd (L : WeightFunction cs) (ω : List B) (I : Finset ℕ) :
    (L.xiProd ω I).coeff (L.posWeight ω I : ℤ) = 1 ∧
      ∀ n : ℤ, (L.posWeight ω I : ℤ) < n → (L.xiProd ω I).coeff n = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨by simp [WeightFunction.xiProd, WeightFunction.posWeight], fun n hn => ?_⟩
    have hn0 : n ≠ 0 := by
      simp only [WeightFunction.posWeight, Finset.sum_empty, Nat.cast_zero] at hn
      omega
    by_contra h
    exact hn0 ((coeff_one_ne_zero_iff n).mp (by simpa [WeightFunction.xiProd] using h))
  | insert i I hi ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hprod : L.xiProd ω (insert i I) = (ω[i]?).elim 1 L.xi * L.xiProd ω I := by
      unfold WeightFunction.xiProd
      rw [Finset.prod_insert hi]
    have hsum : L.posWeight ω (insert i I) =
        ((ω[i]?).elim 0 fun s => L (cs.simple s)) + L.posWeight ω I := by
      unfold WeightFunction.posWeight
      rw [Finset.sum_insert hi]
    rw [hprod, hsum]
    cases hω : ω[i]? with
    | none =>
      simp only [Option.elim_none, one_mul, zero_add]
      exact ⟨ih1, ih2⟩
    | some s =>
      simp only [Option.elim_some]
      have ha : 0 < L (cs.simple s) := L.simple_pos s
      have key : ∀ n : ℤ, (L.xi s * L.xiProd ω I).coeff n =
          (L.xiProd ω I).coeff (n - (L (cs.simple s) : ℤ)) -
            (L.xiProd ω I).coeff (n - -(L (cs.simple s) : ℤ)) := fun n => by
        rw [WeightFunction.xi, sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          coeff_T_mul, coeff_T_mul]
      refine ⟨?_, fun n hn => ?_⟩
      · rw [key]
        push_cast
        rw [show ((L (cs.simple s) : ℤ) + (L.posWeight ω I : ℤ)) - (L (cs.simple s) : ℤ) =
          (L.posWeight ω I : ℤ) by ring, ih1, ih2 _ (by omega)]
        ring
      · rw [key, ih2 _ (by push_cast at hn; omega), ih2 _ (by push_cast at hn; omega)]
        ring

theorem WeightFunction.posWeight_mono (L : WeightFunction cs) (ω : List B) {I J : Finset ℕ}
    (h : I ⊆ J) : L.posWeight ω I ≤ L.posWeight ω J :=
  Finset.sum_le_sum_of_subset h

/-- A proper subset of the set of all positions has smaller weight. -/
theorem WeightFunction.posWeight_lt (L : WeightFunction cs) (ω : List B) {I : Finset ℕ}
    (h : I ⊆ Finset.range ω.length) (hne : I ≠ Finset.range ω.length) :
    L.posWeight ω I < L.posWeight ω (Finset.range ω.length) := by
  obtain ⟨i, hi, hiI⟩ : ∃ i ∈ Finset.range ω.length, i ∉ I := by
    by_contra hcon
    push Not at hcon
    exact hne (Finset.Subset.antisymm h hcon)
  refine Finset.sum_lt_sum_of_subset h hi hiI ?_ (fun _ _ _ => Nat.zero_le _)
  rw [List.getElem?_eq_getElem (Finset.mem_range.mp hi)]
  exact L.simple_pos _

/-- For a reduced word `ω = s₀ ⋯ s_{k-1}`, the weight of the set of all positions is
`L(s₀) + ⋯ + L(s_{k-1}) = L(π(ω))`. -/
theorem WeightFunction.posWeight_range (L : WeightFunction cs) (ω : List B)
    (hω : cs.IsReduced ω) : L.posWeight ω (Finset.range ω.length) = L (cs.wordProd ω) := by
  induction ω using List.reverseRecOn with
  | nil => simp [WeightFunction.posWeight, L.map_one cs]
  | append_singleton ω s ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have hlen : cs.length (cs.wordProd ω * cs.simple s) =
        cs.length (cs.wordProd ω) + cs.length (cs.simple s) := by
      have h1 : cs.length (cs.wordProd (ω ++ [s])) = (ω ++ [s]).length := hω
      rw [cs.wordProd_append, cs.wordProd_singleton] at h1
      have h2 : cs.length (cs.wordProd ω) = ω.length := hω'
      rw [h1, h2, cs.length_simple]
      simp
    rw [cs.wordProd_append, cs.wordProd_singleton, L.map_mul_of_length_add _ _ hlen, ← ih hω']
    unfold WeightFunction.posWeight
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [List.getElem?_append_left (Finset.mem_range.mp hi)]
    · simp

/-! ### The coefficient of `T_z` in `T_x T_y` -/

namespace HeckeBasis

variable {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  (hb : HeckeBasis cs L H)

open Classical in
/-- The coefficient of `T_z` in `T_x T_y` is the sum of the `ξ_I` over the deletion sequences
`I` with `z_I = z` (from the expansion (1.2)). -/
theorem repr_basis_mul_basis_wordProd (x z : W) (ω : List B) (hω : cs.IsReduced ω) :
    hb.basis.repr (hb.basis x * hb.basis (cs.wordProd ω)) z =
      ∑ I ∈ deletionSequences cs x ω,
        if x * cs.wordProd (deleteFrom I 0 ω) = z then L.xiProd ω I else 0 := by
  rw [hb.basis_mul_basis_wordProd x ω hω, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_smul, Finsupp.smul_apply, hb.basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **The naive degree bound.** If `v^n` occurs in `f_{x,y,z}`, then `n ≤ L(y)`. -/
theorem le_weight_of_coeff_ne_zero {x y z : W} {n : ℤ}
    (h : (hb.structConst x y z).coeff n ≠ 0) : n ≤ (L y : ℤ) := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced y
  rw [HeckeBasis.structConst, hb.repr_basis_mul_basis_wordProd x z ω hω,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨I, hI, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hIdel : IsDeletionSequence cs x ω I := mem_deletionSequences.mp hI
  have hsub : I ⊆ Finset.range ω.length := fun i hi => Finset.mem_range.mpr (hIdel.lt_length hi)
  by_contra hlt
  rw [not_le] at hlt
  have hle : (L.posWeight ω I : ℤ) ≤ (L (cs.wordProd ω) : ℤ) := by
    rw [← L.posWeight_range ω hω]
    exact_mod_cast L.posWeight_mono ω hsub
  apply hne
  split_ifs
  · exact (L.coeff_xiProd ω I).2 n (by omega)
  · simp

end HeckeBasis

theorem deleteFrom_eq_nil {I : Finset ℕ} : ∀ (ω : List B) (k : ℕ),
    (∀ j, k ≤ j → j < k + ω.length → j ∈ I) → deleteFrom I k ω = []
  | [], k, _ => deleteFrom_nil I k
  | a :: ω, k, h => by
    rw [deleteFrom_cons_of_mem (h k le_rfl (by simp)), deleteFrom_eq_nil ω (k + 1)
      (fun j h1 h2 => h j (by omega) (by simp; omega))]

/-! ### Every bound is at least `N_L(W)` -/

namespace HeckeBasis

variable {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  (hb : HeckeBasis cs L H)

/-- If `w` is a longest element of a standard parabolic subgroup, then `v^{L(w)}` occurs in
`f_{w,w,w}`, with coefficient `1`: in the expansion (1.2) of `T_w T_w` along a reduced word of
`w`, the term in which every letter is deleted is `ξ_I T_w` with `ξ_I` monic of degree `L(w)`,
and every other term has smaller degree. -/
theorem coeff_structConst_longest {I : Set B} {w : W} (hw : IsLongest cs I w) :
    (hb.structConst w w w).coeff (L w : ℤ) = 1 := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hletters := mem_of_mem_reduced_word cs ω hω hw.1
  have hdel : ∀ i, deleteFrom (Finset.range ω.length) 0 (ω.take i) = [] := fun i =>
    deleteFrom_eq_nil _ 0 fun j _ hj => Finset.mem_range.mpr (by
      have := List.length_take_le' i ω
      omega)
  have hdel' : IsDeletionSequence cs (cs.wordProd ω) ω (Finset.range ω.length) := by
    intro i hi
    have hi' : i < ω.length := Finset.mem_range.mp hi
    refine ⟨hi', ?_⟩
    rw [hdel i, cs.wordProd_nil, mul_one]
    exact hw.isRightDescent (hletters _ (List.getElem_mem hi'))
  have hz : cs.wordProd ω * cs.wordProd (deleteFrom (Finset.range ω.length) 0 ω) =
      cs.wordProd ω := by
    have h := hdel ω.length
    rw [List.take_length] at h
    rw [h, cs.wordProd_nil, mul_one]
  rw [HeckeBasis.structConst, hb.repr_basis_mul_basis_wordProd _ _ ω hω,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (Finset.range ω.length)]
  · rw [ite_eq_left hz, ← L.posWeight_range ω hω]
    exact (L.coeff_xiProd ω _).1
  · intro J hJ hne
    have hJdel := mem_deletionSequences.mp hJ
    have hsub : J ⊆ Finset.range ω.length := fun i hi =>
      Finset.mem_range.mpr (hJdel.lt_length hi)
    split_ifs
    · refine (L.coeff_xiProd ω J).2 _ ?_
      rw [← L.posWeight_range ω hω]
      exact_mod_cast L.posWeight_lt ω hsub hne
    · simp
  · intro h
    exact absurd (mem_deletionSequences.mpr hdel') h

/-- A bound is at least `L(w_I)` for every longest element `w_I` of a standard parabolic
subgroup. -/
theorem le_of_isBound_of_isLongest {I : Set B} {w : W} (hw : IsLongest cs I w) {N : ℕ}
    (h : hb.IsBound N) : L w ≤ N := by
  have h1 := h w w w (L w : ℤ) (by rw [hb.coeff_structConst_longest hw]; exact one_ne_zero)
  exact_mod_cast h1

/-- **Every bound is at least `N_L(W)`**: the bound of Conjecture 1.1 cannot be improved. -/
theorem nL_le_of_isBound [Finite B] {N : ℕ} (h : hb.IsBound N) : nL cs L ≤ N := by
  obtain ⟨I, w, -, hw, hn⟩ := (isGreatest_nL cs L).1
  rw [← hn]
  exact hb.le_of_isBound_of_isLongest hw h

end HeckeBasis

/-! ### Finite Coxeter groups: Conjecture 1.1 holds (Lusztig, Lemma 13.3) -/

variable (cs) in
/-- For the longest element `w₀` of a finite Coxeter group, `ℓ(w₀ y⁻¹) + ℓ(y) = ℓ(w₀)`:
`N(w₀ y⁻¹)` is the complement of `N(y⁻¹)` in `Φ⁺ = N(w₀)`. -/
theorem length_mul_inv_add_of_forall_length_le {w₀ : W}
    (h : ∀ u, cs.length u ≤ cs.length w₀) (y : W) :
    cs.length (w₀ * y⁻¹) + cs.length y = cs.length w₀ := by
  have hset : {γ : B →₀ ℝ | IsInversion cs (w₀ * y⁻¹) γ} =
      {γ : B →₀ ℝ | IsInversion cs w₀ γ} \ {γ : B →₀ ℝ | IsInversion cs y⁻¹ γ} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · intro hγ
      refine ⟨isInversion_of_forall_length_le cs h hγ.isPosRoot, fun hy => ?_⟩
      have hδ : IsRoot cs (rho cs y⁻¹ γ) := hγ.isPosRoot.isRoot.map_rho _
      have hneg : IsPosRoot cs (-(rho cs y⁻¹ γ)) := ⟨hδ.neg, hy.nonpos.neg⟩
      have h1 := (isInversion_of_forall_length_le cs h hneg).nonpos
      rw [map_neg] at h1
      have h2 : Nonpos (rho cs w₀ (rho cs y⁻¹ γ)) := by
        rw [← rho_mul]
        exact hγ.nonpos
      exact (hδ.map_rho w₀).ne_zero (eq_zero_of_nonneg_of_nonpos (nonpos_neg_iff.mp h1) h2)
    · rintro ⟨hγ, hny⟩
      have hδ : IsRoot cs (rho cs y⁻¹ γ) := hγ.isPosRoot.isRoot.map_rho _
      have hδpos : IsPosRoot cs (rho cs y⁻¹ γ) :=
        ⟨hδ, hδ.nonneg_of_not_nonpos fun hn => hny ⟨hγ.isPosRoot, hn⟩⟩
      refine ⟨hγ.isPosRoot, ?_⟩
      show Nonpos (rho cs (w₀ * y⁻¹) γ)
      rw [rho_mul]
      exact (isInversion_of_forall_length_le cs h hδpos).nonpos
  have hsub : {γ : B →₀ ℝ | IsInversion cs y⁻¹ γ} ⊆ {γ : B →₀ ℝ | IsInversion cs w₀ γ} :=
    fun γ hγ => isInversion_of_forall_length_le cs h hγ.isPosRoot
  have hcard := Set.ncard_sdiff hsub (finite_setOf_isInversion cs y⁻¹)
  rw [← hset, ncard_setOf_isInversion cs _ _ rfl, ncard_setOf_isInversion cs _ _ rfl,
    ncard_setOf_isInversion cs _ _ rfl, cs.length_inv] at hcard
  have := h y
  omega

variable (cs) in
/-- In a finite Coxeter group, `L(y) ≤ L(w₀)` for the longest element `w₀`. -/
theorem WeightFunction.le_of_forall_length_le (L : WeightFunction cs) {w₀ : W}
    (h : ∀ u, cs.length u ≤ cs.length w₀) (y : W) : L y ≤ L w₀ := by
  have hlen := length_mul_inv_add_of_forall_length_le cs h y
  have h1 := L.map_mul_of_length_add (w₀ * y⁻¹) y (by rw [inv_mul_cancel_right, hlen])
  rw [inv_mul_cancel_right] at h1
  have h2 : L.toFun w₀ = L.toFun (w₀ * y⁻¹) + L.toFun y := h1
  show L.toFun y ≤ L.toFun w₀
  omega

/-- **Lusztig, Lemma 13.3** (Conjecture 1.1 for finite Coxeter groups): if `W` is finite, then
`N_L(W)` is a bound. Indeed `deg f_{x,y,z} ≤ L(y) ≤ L(w₀) ≤ N_L(W)`. -/
theorem HeckeBasis.isBound_nL_of_finite [Finite B] [Finite W] {L : WeightFunction cs}
    {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H) :
    hb.IsBound (nL cs L) := by
  obtain ⟨w₀, hw₀⟩ := Finite.exists_max fun u : W => cs.length u
  have hmem : L w₀ ∈ longestWeights cs L := by
    have htop : parabolic cs (Set.univ : Set B) = ⊤ := by
      unfold parabolic
      rw [Set.image_univ, cs.subgroup_closure_range_simple]
    refine ⟨Set.univ, w₀, Set.toFinite _, ⟨?_, fun u _ => hw₀ u⟩, rfl⟩
    rw [htop]
    exact Subgroup.mem_top w₀
  have hle : L w₀ ≤ nL cs L := (isGreatest_nL cs L).2 hmem
  intro x y z n hn
  have h1 := hb.le_weight_of_coeff_ne_zero hn
  have h2 : (L y : ℤ) ≤ (nL cs L : ℤ) := by
    exact_mod_cast (L.le_of_forall_length_le cs hw₀ y).trans hle
  omega

/-! ### `N(W) ≤ N'(W)`, with equality for finite Coxeter groups -/

variable (cs) in
/-- `N_L(W) ≤ N'(W) L_m`: the bound of Theorem 1.3 is at least the conjectural one. -/
theorem nL_le_nPrime_mul [Finite B] (L : WeightFunction cs) {m : ℕ}
    (hm : ∀ i : B, L (cs.simple i) ≤ m) : nL cs L ≤ nPrime cs * m := by
  obtain ⟨H, _, _, ⟨hb⟩⟩ := exists_heckeBasis cs L
  exact hb.nL_le_of_isBound (hb.isBound_nPrime_mul hm)

variable (cs) in
/-- **§5.** `N(W) ≤ N'(W)`. -/
theorem nL_ofLength_le_nPrime [Finite B] :
    nL cs (WeightFunction.ofLength cs) ≤ nPrime cs := by
  have h := nL_le_nPrime_mul cs (WeightFunction.ofLength cs) (m := 1) fun i => by
    show cs.length (cs.simple i) ≤ 1
    rw [cs.length_simple]
  rwa [mul_one] at h

variable (cs) in
/-- **§5.1.** For a finite Coxeter group, `N'(W) = N(W)`. -/
theorem nPrime_eq_nL_of_finite [Finite B] [Finite W] :
    nPrime cs = nL cs (WeightFunction.ofLength cs) := by
  refine le_antisymm ?_ (nL_ofLength_le_nPrime cs)
  obtain ⟨𝔔, h𝔔, hcard⟩ := exists_isIntersecting_encard_eq_nPrime cs
  have h := encard_le_nL_of_finite cs h𝔔
  rw [hcard] at h
  exact_mod_cast h

/-! ### Appendix A: the weight of a reflection is well defined -/

/-- Conjugate simple reflections have the same weight. Hence `L'(w s w⁻¹) := L(s)` is a well
defined function on the set of reflections (paper, Appendix A). -/
theorem WeightFunction.simple_eq_of_conj (L : WeightFunction cs) {i j : B} {w : W}
    (h : w * cs.simple i * w⁻¹ = cs.simple j) : L (cs.simple i) = L (cs.simple j) := by
  wlog hlen : cs.length (w * cs.simple i) = cs.length w + 1 generalizing w
  · have hlen' : cs.length (w * cs.simple i) + 1 = cs.length w :=
      (cs.length_mul_simple w i).resolve_left hlen
    refine this (w := w * cs.simple i) ?_ ?_
    · rw [mul_inv_rev, cs.inv_simple, mul_assoc w, cs.simple_mul_simple_self, mul_one,
        ← mul_assoc]
      exact h
    · rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
      omega
  have hcomm : w * cs.simple i = cs.simple j * w := by
    rw [← h]
    group
  have h1 := L.map_mul_of_length_add w (cs.simple i) (by rw [hlen, cs.length_simple])
  have h2 := L.map_mul_of_length_add (cs.simple j) w
    (by rw [← hcomm, hlen, cs.length_simple]; omega)
  rw [hcomm, h2] at h1
  have h3 : L.toFun (cs.simple j) + L.toFun w = L.toFun w + L.toFun (cs.simple i) := h1
  show L.toFun (cs.simple i) = L.toFun (cs.simple j)
  omega

end LusztigBound
