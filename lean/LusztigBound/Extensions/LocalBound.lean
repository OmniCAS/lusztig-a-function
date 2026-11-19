/-
The local sharp bound, the sharp bound in arbitrary rank, and the sandwich property.

* `local_bound`: if `x ∈ W_I`, `y ∈ W_J` and `v^n` occurs in `f_{x,y,z}`, then
  `n ≤ L(w_K)` for some finite `W_K` with `K ⊆ I ∩ J`. Write `x = x¹ x₂`, `y = y₁ y²` with
  `x₂, y₁ ∈ W_K`, `K = supp(x) ∩ supp(y)` and `x¹`, `y²` minimal; then
  `T_x T_y = ∑_u f_{x₂,y₁,u} T_{x¹ u y²}` with distinct `x¹ u y²`, and `f_{x₂,y₁,u}` is a structure
  constant of the Hecke algebra of the finite-rank Coxeter system `W_K`, to which Lusztig's sharp
  bound applies. `local_bound_right`, `local_bound_left`: the same with the pairs `(y, z)` and
  `(x, z)`, by the cyclic symmetry of the `f_{x,y,z}`.
* No finiteness of `S` is assumed anywhere in this file: `(W, S, L)` is bounded iff the numbers
  `L(w_I)` are bounded, and then `N_L(W) = sup L(w_I)` is the least bound
  (`isBound_iff_longestWeights_le`, `sharp_bound_isLeast_of_bddAbove`), and the **a**-function
  takes its greatest value `N_L(W)` (`klData_a_isGreatest`).
* `sandwich_of_isBound`: if `L(w_I)` is a bound, then `ℓ(x w_I y) = ℓ(x) + ℓ(w_I) + ℓ(y)` for `x`
  without right descents in `I` and `y` without left descents in `I`. Otherwise some `f_{xw,y,z}`
  has a term `v^k`, `k ≥ 1` (`exists_coeff_pos_of_length_lt`), and then `f_{xw,wy,z}`, which
  contains `f_{w,w,w} f_{xw,y,z}` without cancellation, has degree `> L(w_I)`.
-/
import LusztigBound.Extensions.Parabolic
import LusztigBound.Sharp.Main
import LusztigBound.KL.Cells

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-! ### Coset representatives and supports -/

/-- Minimal representatives of left cosets `x W_K` exist (for any `K`): `x = x¹ x₂` with
`x₂ ∈ W_K` and `x¹` without right descents in `K`. -/
theorem exists_mul_right_min (K : Set B) (x : W) :
    ∃ x₁ x₂ : W, x = x₁ * x₂ ∧ x₂ ∈ parabolic cs K ∧ ∀ i ∈ K, ¬cs.IsRightDescent x₁ i := by
  classical
  have hex : ∃ n : ℕ, ∃ k ∈ parabolic cs K, cs.length (x * k) = n :=
    ⟨_, 1, Subgroup.one_mem _, rfl⟩
  obtain ⟨k₀, hk₀, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ k ∈ parabolic cs K, cs.length (x * k₀) ≤ cs.length (x * k) := by
    intro k hk
    rw [hlen]
    exact Nat.find_min' hex ⟨k, hk, rfl⟩
  refine ⟨x * k₀, k₀⁻¹, by group, (parabolic cs K).inv_mem hk₀, fun i hi hd => ?_⟩
  have h1 := hmin (k₀ * cs.simple i) ((parabolic cs K).mul_mem hk₀ (simple_mem_parabolic cs hi))
  rw [← mul_assoc] at h1
  have h2 : cs.length (x * k₀ * cs.simple i) < cs.length (x * k₀) := hd
  omega

/-- Minimal representatives of right cosets `W_K y`: `y = y₁ y²` with `y₁ ∈ W_K` and `y²` without
left descents in `K`. -/
theorem exists_mul_left_min (K : Set B) (y : W) :
    ∃ y₁ y₂ : W, y = y₁ * y₂ ∧ y₁ ∈ parabolic cs K ∧ ∀ i ∈ K, ¬cs.IsLeftDescent y₂ i := by
  obtain ⟨a, b, hab, hb, ha⟩ := exists_mul_right_min (cs := cs) K y⁻¹
  refine ⟨b⁻¹, a⁻¹, ?_, (parabolic cs K).inv_mem hb, fun i hi hd => ha i hi ?_⟩
  · rw [← mul_inv_rev, ← hab, inv_inv]
  · exact cs.isLeftDescent_inv_iff.mp hd

/-- If `y` has no left descent in `I`, then `ℓ(k y) = ℓ(k) + ℓ(y)` for `k ∈ W_I`. -/
theorem length_mul_of_forall_not_isLeftDescent {I : Set B} {y : W}
    (hy : ∀ i ∈ I, ¬cs.IsLeftDescent y i) {k : W} (hk : k ∈ parabolic cs I) :
    cs.length (k * y) = cs.length k + cs.length y := by
  have h := length_mul_of_forall_not_isRightDescent cs
    (fun i hi hd => hy i hi (cs.isRightDescent_inv_iff.mp hd)) ((parabolic cs I).inv_mem hk)
  rw [← mul_inv_rev, cs.length_inv, cs.length_inv, cs.length_inv] at h
  omega

/-- An element of `W_J` has its left descents in `J`. -/
theorem not_isLeftDescent_of_mem_parabolic {J : Set B} {y : W} (hy : y ∈ parabolic cs J) {j : B}
    (hj : j ∉ J) : ¬cs.IsLeftDescent y j := fun hd =>
  not_isRightDescent_of_mem_parabolic cs ((parabolic cs J).inv_mem hy) hj
    (cs.isRightDescent_inv_iff.mpr hd)

/-- Every element of `W_I` lies in `W_{I₀}` for a finite `I₀ ⊆ I` (the letters of a reduced
word). -/
theorem exists_finite_support (I : Set B) {x : W} (hx : x ∈ parabolic cs I) :
    ∃ I₀ : Set B, I₀.Finite ∧ I₀ ⊆ I ∧ x ∈ parabolic cs I₀ := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced x
  exact ⟨{i | i ∈ ω}, ω.finite_toSet, fun i hi => mem_of_mem_reduced_word cs ω hω hx i hi,
    wordProd_mem_parabolic cs ω fun _ hs => hs⟩

theorem mem_parabolic_univ (x : W) : x ∈ parabolic cs Set.univ := by
  unfold parabolic
  rw [Set.image_univ, cs.subgroup_closure_range_simple]
  exact Subgroup.mem_top x

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-! ### The local bound -/

/-- **Lusztig's sharp bound in a finite-rank parabolic subgroup.** If `K` is finite,
`a, b ∈ W_K` and `v^n` occurs in `f_{a,b,c}`, then `n ≤ L(w_{K'})` for some finite `W_{K'}`,
`K' ⊆ K`. -/
theorem exists_longest_of_coeff_ne_zero {K : Set B} (hK : K.Finite) {a b c : W}
    (ha : a ∈ parabolic cs K) (hb_ : b ∈ parabolic cs K) {n : ℤ}
    (h : (hb.structConst a b c).coeff n ≠ 0) :
    ∃ (K' : Set B) (w : W), K' ⊆ K ∧ (parabolic cs K' : Set W).Finite ∧ IsLongest cs K' w ∧
      n ≤ (L w : ℤ) := by
  have : Finite K := hK.to_subtype
  obtain ⟨H', hR, hA, ⟨hb'⟩⟩ := exists_heckeBasis (parabolicSystem cs K) (parabolicWeight L K)
  have hc : c ∈ parabolic cs K := by
    by_contra hc
    rw [structConst_eq_zero_of_notMem hb ha hb_ hc] at h
    exact h rfl
  have e := structConst_coe hb hb' ⟨a, ha⟩ ⟨b, hb_⟩ ⟨c, hc⟩
  have h' : (hb'.structConst ⟨a, ha⟩ ⟨b, hb_⟩ ⟨c, hc⟩).coeff n ≠ 0 := by
    rw [← e]
    exact h
  have hn := hb'.isBound_nL _ _ _ _ h'
  obtain ⟨I', w', hfin, hw', hL⟩ :=
    (isGreatest_nL (parabolicSystem cs K) (parabolicWeight L K)).1
  refine ⟨Subtype.val '' I', (w' : W), ?_, ?_, ⟨?_, fun u hu => ?_⟩, ?_⟩
  · rintro _ ⟨k, -, rfl⟩
    exact k.2
  · rw [← map_parabolic I', Subgroup.coe_map]
    exact hfin.image _
  · rw [← map_parabolic I']
    exact ⟨w', hw'.1, rfl⟩
  · rw [← map_parabolic I'] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    rw [Subgroup.coe_subtype, length_coe, length_coe]
    exact hw'.2 u' hu'
  · rw [← parabolicWeight_apply, hL]
    exact hn

/-- **The local sharp bound.** If `x ∈ W_I`, `y ∈ W_J` and `v^n` occurs in `f_{x,y,z}`, then
`n ≤ L(w_K)` for some finite standard parabolic subgroup `W_K` with `K ⊆ I ∩ J`. -/
theorem local_bound {I J : Set B} {x y z : W} (hx : x ∈ parabolic cs I)
    (hy : y ∈ parabolic cs J) {n : ℤ} (h : (hb.structConst x y z).coeff n ≠ 0) :
    ∃ (K : Set B) (w : W), K ⊆ I ∩ J ∧ (parabolic cs K : Set W).Finite ∧ IsLongest cs K w ∧
      n ≤ (L w : ℤ) := by
  classical
  obtain ⟨I₀, hI₀, hI₀I, hxI₀⟩ := exists_finite_support I hx
  obtain ⟨J₀, -, hJ₀J, hyJ₀⟩ := exists_finite_support J hy
  have hK₀ : (I₀ ∩ J₀).Finite := hI₀.inter_of_left J₀
  have hK₀I₀ : I₀ ∩ J₀ ⊆ I₀ := Set.inter_subset_left
  have hK₀J₀ : I₀ ∩ J₀ ⊆ J₀ := Set.inter_subset_right
  obtain ⟨x₁, x₂, rfl, hx₂, hx₁⟩ := exists_mul_right_min (cs := cs) (I₀ ∩ J₀) x
  obtain ⟨y₁, y₂, rfl, hy₁, hy₂⟩ := exists_mul_left_min (cs := cs) (I₀ ∩ J₀) y
  have hx₁I₀ : x₁ ∈ parabolic cs I₀ := by
    have h1 := (parabolic cs I₀).mul_mem hxI₀
      ((parabolic cs I₀).inv_mem (parabolic_mono cs hK₀I₀ hx₂))
    rwa [mul_inv_cancel_right] at h1
  have hy₂J₀ : y₂ ∈ parabolic cs J₀ := by
    have h1 := (parabolic cs J₀).mul_mem
      ((parabolic cs J₀).inv_mem (parabolic_mono cs hK₀J₀ hy₁)) hyJ₀
    rwa [inv_mul_cancel_left] at h1
  -- `y²` has no left descent in `I₀`
  have hy₂I₀ : ∀ i ∈ I₀, ¬cs.IsLeftDescent y₂ i := by
    intro i hi hd
    by_cases hj : i ∈ J₀
    · exact hy₂ i ⟨hi, hj⟩ hd
    · exact not_isLeftDescent_of_mem_parabolic hy₂J₀ hj hd
  have hTx : hb.basis (x₁ * x₂) = hb.basis x₁ * hb.basis x₂ :=
    (hb.basis_mul_basis _ _ (length_mul_of_forall_not_isRightDescent cs hx₁ hx₂)).symm
  have hTy : hb.basis (y₁ * y₂) = hb.basis y₁ * hb.basis y₂ :=
    (hb.basis_mul_basis _ _ (length_mul_of_forall_not_isLeftDescent hy₂ hy₁)).symm
  have hTu : ∀ u ∈ parabolic cs (I₀ ∩ J₀),
      hb.basis x₁ * hb.basis u * hb.basis y₂ = hb.basis (x₁ * u * y₂) := by
    intro u hu
    rw [hb.basis_mul_basis _ _ (length_mul_of_forall_not_isRightDescent cs hx₁ hu)]
    have hxu : x₁ * u ∈ parabolic cs I₀ :=
      (parabolic cs I₀).mul_mem hx₁I₀ (parabolic_mono cs hK₀I₀ hu)
    rw [hb.basis_mul_basis _ _ (length_mul_of_forall_not_isLeftDescent hy₂I₀ hxu)]
  have hsupp : ∀ u ∈ (hb.basis.repr (hb.basis x₂ * hb.basis y₁)).support,
      u ∈ parabolic cs (I₀ ∩ J₀) := by
    intro u hu
    by_contra hnot
    exact (Finsupp.mem_support_iff.mp hu) (structConst_eq_zero_of_notMem hb hx₂ hy₁ hnot)
  -- `T_x T_y = ∑_u f_{x₂,y₁,u} T_{x¹ u y²}`
  have hexp : hb.structConst (x₁ * x₂) (y₁ * y₂) z =
      ∑ u ∈ (hb.basis.repr (hb.basis x₂ * hb.basis y₁)).support,
        hb.basis.repr (hb.basis x₂ * hb.basis y₁) u * (if x₁ * u * y₂ = z then 1 else 0) := by
    unfold HeckeBasis.structConst
    rw [hTx, hTy]
    have e : hb.basis x₁ * hb.basis x₂ * (hb.basis y₁ * hb.basis y₂) =
        hb.basis x₁ * (hb.basis x₂ * hb.basis y₁) * hb.basis y₂ := by
      simp only [mul_assoc]
    rw [e]
    conv_lhs => rw [← hb.basis.linearCombination_repr (hb.basis x₂ * hb.basis y₁),
      Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.mul_sum, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [mul_smul_comm, smul_mul_assoc, hTu u (hsupp u hu), map_smul, hb.basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  obtain ⟨u, hu, hne⟩ : ∃ u ∈ (hb.basis.repr (hb.basis x₂ * hb.basis y₁)).support,
      (hb.basis.repr (hb.basis x₂ * hb.basis y₁) u *
        (if x₁ * u * y₂ = z then 1 else 0)).coeff n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h
    rw [hexp]
    exact Finset.sum_induction _ (fun q : ℤ[T;T⁻¹] => q.coeff n = 0)
      (fun a b ha hb => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, add_zero])
      (by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]) hcon
  have hz : x₁ * u * y₂ = z := by
    by_contra hz
    rw [ite_eq_right hz, mul_zero] at hne
    exact hne rfl
  rw [ite_eq_left hz, mul_one] at hne
  obtain ⟨K, w, hK, hfin, hw, hn⟩ :=
    hb.exists_longest_of_coeff_ne_zero hK₀ hx₂ hy₁ (c := u) hne
  exact ⟨K, w, fun k hk => ⟨hI₀I (hK₀I₀ (hK hk)), hJ₀J (hK₀J₀ (hK hk))⟩, hfin, hw, hn⟩

/-- The local bound for the pair `(y, z)`: if `y ∈ W_I`, `z ∈ W_J` and `v^n` occurs in
`f_{x,y,z}`, then `n ≤ L(w_K)` for some finite `W_K` with `K ⊆ I ∩ J`. -/
theorem local_bound_right {I J : Set B} {x y z : W} (hy : y ∈ parabolic cs I)
    (hz : z ∈ parabolic cs J) {n : ℤ} (h : (hb.structConst x y z).coeff n ≠ 0) :
    ∃ (K : Set B) (w : W), K ⊆ I ∩ J ∧ (parabolic cs K : Set W).Finite ∧ IsLongest cs K w ∧
      n ≤ (L w : ℤ) := by
  rw [hb.structConst_cyclic] at h
  exact hb.local_bound hy ((parabolic cs J).inv_mem hz) h

/-- The local bound for the pair `(x, z)`: if `x ∈ W_I`, `z ∈ W_J` and `v^n` occurs in
`f_{x,y,z}`, then `n ≤ L(w_K)` for some finite `W_K` with `K ⊆ I ∩ J`. -/
theorem local_bound_left {I J : Set B} {x y z : W} (hx : x ∈ parabolic cs I)
    (hz : z ∈ parabolic cs J) {n : ℤ} (h : (hb.structConst x y z).coeff n ≠ 0) :
    ∃ (K : Set B) (w : W), K ⊆ I ∩ J ∧ (parabolic cs K : Set W).Finite ∧ IsLongest cs K w ∧
      n ≤ (L w : ℤ) := by
  rw [hb.structConst_cyclic, hb.structConst_cyclic, inv_inv] at h
  obtain ⟨K, w, hK, hfin, hw, hn⟩ := hb.local_bound ((parabolic cs J).inv_mem hz) hx h
  exact ⟨K, w, fun k hk => ⟨(hK hk).2, (hK hk).1⟩, hfin, hw, hn⟩

/-! ### Arbitrary rank -/

/-- `N` is a bound iff `L(w_I) ≤ N` for every finite `W_I`. -/
theorem isBound_iff_longestWeights_le (N : ℕ) :
    hb.IsBound N ↔ ∀ n ∈ longestWeights cs L, n ≤ N := by
  constructor
  · rintro h _ ⟨I, w, -, hw, rfl⟩
    exact hb.le_of_isBound_of_isLongest hw h
  · intro h x y z n hn
    obtain ⟨K, w, -, hfin, hw, hle⟩ :=
      hb.local_bound (mem_parabolic_univ x) (mem_parabolic_univ y) hn
    have h1 := h (L w) ⟨K, w, hfin, hw, rfl⟩
    have h2 : (L w : ℤ) ≤ N := by exact_mod_cast h1
    omega

/-- `(W, S, L)` is bounded iff the numbers `L(w_I)` are bounded. -/
theorem bounded_iff_bddAbove_longestWeights :
    (∃ N : ℕ, hb.IsBound N) ↔ BddAbove (longestWeights cs L) :=
  ⟨fun ⟨N, h⟩ => ⟨N, (hb.isBound_iff_longestWeights_le N).mp h⟩,
    fun ⟨N, h⟩ => ⟨N, (hb.isBound_iff_longestWeights_le N).mpr h⟩⟩

/-- **Lusztig's sharp bound in arbitrary rank**: if the numbers `L(w_I)` are bounded, then
`N_L(W) = sup L(w_I)` is the least bound. -/
theorem sharp_bound_isLeast_of_bddAbove (h : BddAbove (longestWeights cs L)) :
    IsLeast {N : ℕ | hb.IsBound N} (nL cs L) := by
  refine ⟨(hb.isBound_iff_longestWeights_le _).mpr fun n hn => le_csSup h hn, fun N hN => ?_⟩
  exact csSup_le ⟨0, zero_mem_longestWeights cs L⟩ ((hb.isBound_iff_longestWeights_le N).mp hN)

/-- If `N` is the least bound, the **a**-function takes the value `N`. -/
theorem exists_aFun_eq_of_isLeast {N : ℕ} (hN : IsLeast {N : ℕ | hb.IsBound N} N) :
    ∃ z : W, hb.aFun z = N := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ z, hb.aFun z < N := fun z => lt_of_le_of_ne (hb.aFun_le hN.1 z) (hcon z)
  have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hlt 1)
  have hb' : hb.IsBound (N - 1) := by
    refine hb.isBound_of_degLE_klStructConst fun x y z k hk => ?_
    by_contra hne
    have h1 := hb.le_aFun hN.1 hne
    have h2 := hlt z
    have h3 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
      rw [Nat.cast_sub hpos]
      simp
    rw [h3] at hk
    omega
  have h4 := hN.2 hb'
  omega

/-! ### Top coefficients of `h` and `f` -/

/-- If the coefficients of `X` in the standard basis have degree `≤ N`, then the coefficients of
`v^N` in its coordinates in the standard basis and in the Kazhdan–Lusztig basis agree:
`X = ∑_u X_u T_u = ∑_u X_u c_u + ∑_u X_u (T_u - c_u)`, and the last sum has coefficients of degree
`≤ N - 1`. -/
theorem coeff_klBasis_repr_eq {N : ℤ} {X : H} (hX : hb.DegCoeff X N) (z : W) :
    (hb.klBasis.repr X z).coeff N = (hb.basis.repr X z).coeff N := by
  have hXE : X = Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl (hb.basis.repr X) +
      ∑ u ∈ (hb.basis.repr X).support, hb.basis.repr X u • (hb.basis u - hb.kl u) := by
    conv_lhs => rw [← hb.basis.linearCombination_repr X]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_sub, Finset.sum_sub_distrib]
    abel
  have hE : hb.DegCoeff (∑ u ∈ (hb.basis.repr X).support,
      hb.basis.repr X u • (hb.basis u - hb.kl u)) (N - 1) := by
    intro w
    simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine DegLE.sum fun u _ => ?_
    have hneg : DegLE (hb.basis.repr (hb.basis u - hb.kl u) w) (-1) := by
      have h1 := isNegative_iff_degLE.mp (hb.isNegative_repr_kl_sub u w)
      have e : hb.basis.repr (hb.basis u - hb.kl u) w =
          -hb.basis.repr (hb.kl u - hb.basis u) w := by
        rw [← Finsupp.neg_apply, ← map_neg, neg_sub]
      rw [e]
      intro k hk
      rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h1 k hk, neg_zero]
    have h2 := (hX u).mul hneg
    have e2 : N + -1 = N - 1 := by ring
    rwa [e2] at h2
  conv_lhs => rw [hXE]
  rw [map_add, Finsupp.add_apply, hb.klBasis_repr_linearCombination,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hb.degLE_klBasis_repr hE z N (by omega),
    add_zero]

/-- **The top coefficients of `h_{x,y,z}` and `f_{x,y,z}` agree**: if `N` is a bound, the
coefficients of `v^N` in `h_{x,y,z}` and in `f_{x,y,z}` are equal. -/
theorem coeff_klStructConst_eq {N : ℕ} (hN : hb.IsBound N) (x y z : W) :
    (hb.klStructConst x y z).coeff N = (hb.structConst x y z).coeff N := by
  have hEx : hb.DegCoeff (hb.kl x - hb.basis x) (-1) := fun w =>
    isNegative_iff_degLE.mp (hb.isNegative_repr_kl_sub x w)
  have hEy : hb.DegCoeff (hb.kl y - hb.basis y) (-1) := fun w =>
    isNegative_iff_degLE.mp (hb.isNegative_repr_kl_sub y w)
  have h1 := DegCoeff.mul hN hEx (hb.degCoeff_kl y)
  have h2 := DegCoeff.mul hN (degCoeff_basis (hb := hb) x) hEy
  have hR : hb.DegCoeff (hb.kl x * hb.kl y - hb.basis x * hb.basis y) (N - 1) := by
    have e : hb.kl x * hb.kl y - hb.basis x * hb.basis y =
        (hb.kl x - hb.basis x) * hb.kl y + hb.basis x * (hb.kl y - hb.basis y) := by
      noncomm_ring
    intro w
    rw [e, map_add, Finsupp.add_apply]
    refine ((h1 w).mono ?_).add ((h2 w).mono ?_) <;> omega
  have hT : hb.DegCoeff (hb.basis x * hb.basis y) N := fun w =>
    (hb.isBound_iff_degLE N).mp hN x y w
  unfold klStructConst structConst
  have e : hb.kl x * hb.kl y = hb.basis x * hb.basis y +
      (hb.kl x * hb.kl y - hb.basis x * hb.basis y) := by abel
  rw [e, map_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    hb.coeff_klBasis_repr_eq hT z, hb.degLE_klBasis_repr hR z N (by omega), add_zero]

/-! ### The sandwich property -/

open Classical in
/-- `f_{a,b,z} = f_{as,sb,z} + ξ_s f_{a,sb,z}`, the second term only if `as < a`, for a left
descent `s` of `b`. -/
theorem structConst_of_isLeftDescent {a b : W} {s : B} (hs : cs.IsLeftDescent b s) (z : W) :
    hb.structConst a b z = hb.structConst (a * cs.simple s) (cs.simple s * b) z +
      if cs.IsRightDescent a s then L.xi s * hb.structConst a (cs.simple s * b) z else 0 := by
  unfold HeckeBasis.structConst
  have hlen : cs.length (cs.simple s * (cs.simple s * b)) =
      cs.length (cs.simple s) + cs.length (cs.simple s * b) := by
    rw [cs.simple_mul_simple_cancel_left, cs.length_simple]
    have := cs.isLeftDescent_iff.mp hs
    omega
  have hb' : hb.basis b = hb.basis (cs.simple s) * hb.basis (cs.simple s * b) := by
    rw [hb.basis_mul_basis _ _ hlen, cs.simple_mul_simple_cancel_left]
  rw [hb', ← mul_assoc, hb.basis_mul_simple]
  split_ifs
  · rw [add_mul, smul_mul_assoc, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
  · rw [add_zero, add_zero]

theorem zero_or_top_add {p q : ℤ[T;T⁻¹]} (hp : p = 0 ∨ ∃ d : ℤ, 0 ≤ d ∧ Top p d)
    (hq : q = 0 ∨ ∃ d : ℤ, 0 ≤ d ∧ Top q d) : p + q = 0 ∨ ∃ d : ℤ, 0 ≤ d ∧ Top (p + q) d := by
  rcases hp with rfl | ⟨d, hd, hpd⟩
  · rwa [zero_add]
  rcases hq with rfl | ⟨e, he, hqe⟩
  · rw [add_zero]
    exact Or.inr ⟨d, hd, hpd⟩
  · exact Or.inr ⟨max d e, le_max_of_le_left hd, hpd.add hqe⟩

/-- A non-zero structure constant has a positive leading coefficient in a degree `≥ 0`. -/
theorem structConst_eq_zero_or_top : ∀ (n : ℕ) (a b : W), cs.length b = n → ∀ z : W,
    hb.structConst a b z = 0 ∨ ∃ d : ℤ, 0 ≤ d ∧ Top (hb.structConst a b z) d := by
  classical
  intro n
  induction n with
  | zero =>
    intro a b hb0 z
    rw [cs.length_eq_zero_iff] at hb0
    subst hb0
    unfold HeckeBasis.structConst
    rw [hb.basis_one, mul_one, hb.basis.repr_self, Finsupp.single_apply]
    split_ifs
    · exact Or.inr ⟨0, le_refl 0, monicDeg_one.top⟩
    · exact Or.inl rfl
  | succ n ih =>
    intro a b hbn z
    have hb1 : b ≠ 1 := by
      rintro rfl
      rw [cs.length_one] at hbn
      omega
    obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hb1
    have hlen : cs.length (cs.simple s * b) = n := by
      have := cs.isLeftDescent_iff.mp hs
      omega
    rw [hb.structConst_of_isLeftDescent hs]
    refine zero_or_top_add (ih _ _ hlen z) ?_
    split_ifs
    · rcases ih a _ hlen z with h0 | ⟨d, hd, htop⟩
      · rw [h0, mul_zero]
        exact Or.inl rfl
      · have hL : (0 : ℤ) ≤ (L (cs.simple s) : ℤ) := Int.natCast_nonneg _
        exact Or.inr ⟨_, by omega, (L.monicDeg_xi s).top.mul htop⟩
    · exact Or.inl rfl

/-- If `ℓ(ab) < ℓ(a) + ℓ(b)`, some `f_{a,b,z}` has a term `v^k` with `k ≥ 1`. -/
theorem exists_coeff_pos_of_length_lt : ∀ (n : ℕ) (a b : W), cs.length b = n →
    cs.length (a * b) < cs.length a + cs.length b →
      ∃ (z : W) (k : ℤ), 1 ≤ k ∧ (hb.structConst a b z).coeff k ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro a b hb0 hlt
    rw [cs.length_eq_zero_iff] at hb0
    subst hb0
    rw [mul_one, cs.length_one] at hlt
    omega
  | succ n ih =>
    intro a b hbn hlt
    have hb1 : b ≠ 1 := by
      rintro rfl
      rw [cs.length_one] at hbn
      omega
    obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hb1
    have hlen : cs.length (cs.simple s * b) = n := by
      have := cs.isLeftDescent_iff.mp hs
      omega
    by_cases hd : cs.IsRightDescent a s
    · -- some `f_{a,sb,z}` is non-zero; its multiple by `ξ_s` has degree `≥ L(s) ≥ 1`
      obtain ⟨z, hz⟩ : ∃ z, hb.structConst a (cs.simple s * b) z ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : hb.basis a * hb.basis (cs.simple s * b) = 0 :=
          hb.basis.repr.injective (by rw [map_zero]; exact Finsupp.ext hall)
        have hunit := (hb.isUnit_basis a).mul (hb.isUnit_basis (cs.simple s * b))
        rw [h0, isUnit_zero_iff] at hunit
        have h1 := congrArg (fun X => hb.basis.repr X 1) hunit
        simp only [map_zero, Finsupp.zero_apply] at h1
        rw [← hb.basis_one, hb.basis.repr_self, Finsupp.single_eq_same] at h1
        exact one_ne_zero h1.symm
      obtain ⟨d, hd0, htop⟩ := (hb.structConst_eq_zero_or_top _ a _ hlen z).resolve_left hz
      have htop' := (L.monicDeg_xi s).top.mul htop
      obtain ⟨m, hm, hmtop⟩ := htop'.exists_top_add' (hb.posLead_structConst
        (a * cs.simple s) (cs.simple s * b) z)
      have hL : 1 ≤ (L (cs.simple s) : ℤ) := by exact_mod_cast L.simple_pos s
      refine ⟨z, m, by omega, ?_⟩
      rw [hb.structConst_of_isLeftDescent hs, ite_eq_left hd]
      exact hmtop.1.ne'
    · have hlen' : cs.length (a * cs.simple s * (cs.simple s * b)) <
          cs.length (a * cs.simple s) + cs.length (cs.simple s * b) := by
        have e : a * cs.simple s * (cs.simple s * b) = a * b := by
          rw [mul_assoc, cs.simple_mul_simple_cancel_left]
        rw [e, cs.not_isRightDescent_iff.mp hd]
        omega
      obtain ⟨z, k, hk, hne⟩ := ih _ _ hlen hlen'
      refine ⟨z, k, hk, ?_⟩
      rw [hb.structConst_of_isLeftDescent hs, ite_eq_right hd, add_zero]
      exact hne

/-- **The sandwich property**: if `L(w_I)` is a bound, then `ℓ(x w_I y) = ℓ(x) + ℓ(w_I) + ℓ(y)`
for `x` without right descents in `I` and `y` without left descents in `I`. -/
theorem sandwich_of_isBound {I : Set B} {w : W} (hw : IsLongest cs I w)
    (hN : hb.IsBound (L w)) {x y : W} (hx : ∀ i ∈ I, ¬cs.IsRightDescent x i)
    (hy : ∀ i ∈ I, ¬cs.IsLeftDescent y i) :
    cs.length (x * w * y) = cs.length x + cs.length w + cs.length y := by
  have hxw : cs.length (x * w) = cs.length x + cs.length w :=
    length_mul_of_forall_not_isRightDescent cs hx hw.1
  have hwy : cs.length (w * y) = cs.length w + cs.length y :=
    length_mul_of_forall_not_isLeftDescent hy hw.1
  suffices hs : cs.length (x * w * y) = cs.length (x * w) + cs.length y by omega
  by_contra hne
  have hlt : cs.length (x * w * y) < cs.length (x * w) + cs.length y :=
    lt_of_le_of_ne (cs.length_mul_le _ _) hne
  obtain ⟨z, k, hk, hcoeff⟩ := hb.exists_coeff_pos_of_length_lt _ (x * w) y rfl hlt
  have hsupp : ∀ u ∈ (hb.basis.repr (hb.basis w * hb.basis w)).support,
      u ∈ parabolic cs I := by
    intro u hu
    by_contra hnot
    exact (Finsupp.mem_support_iff.mp hu) (structConst_eq_zero_of_notMem hb hw.1 hw.1 hnot)
  -- `f_{xw,wy,z} = ∑_u f_{w,w,u} f_{xu,y,z}`
  have hexp : hb.structConst (x * w) (w * y) z =
      ∑ u ∈ (hb.basis.repr (hb.basis w * hb.basis w)).support,
        hb.basis.repr (hb.basis w * hb.basis w) u * hb.structConst (x * u) y z := by
    unfold HeckeBasis.structConst
    rw [← hb.basis_mul_basis _ _ hxw, ← hb.basis_mul_basis _ _ hwy]
    have e : hb.basis x * hb.basis w * (hb.basis w * hb.basis y) =
        hb.basis x * (hb.basis w * hb.basis w) * hb.basis y := by
      simp only [mul_assoc]
    rw [e]
    conv_lhs => rw [← hb.basis.linearCombination_repr (hb.basis w * hb.basis w),
      Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.mul_sum, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [mul_smul_comm, smul_mul_assoc,
      hb.basis_mul_basis _ _ (length_mul_of_forall_not_isRightDescent cs hx (hsupp u hu)),
      map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hww : MonicDeg (hb.structConst w w w) (L w) := hb.monicDeg_structConst_longest_mid hw hw.1
  have hwmem : w ∈ (hb.basis.repr (hb.basis w * hb.basis w)).support := by
    rw [Finsupp.mem_support_iff]
    exact hww.top.ne_zero
  obtain ⟨d, hdtop⟩ : ∃ d, Top (hb.structConst (x * w) y z) d := by
    rcases hb.posLead_structConst (x * w) y z with h0 | hd
    · rw [h0] at hcoeff
      exact absurd rfl hcoeff
    · exact hd
  have hkd : k ≤ d := by
    by_contra hkd
    exact hcoeff (hdtop.2 k (by omega))
  have hterm : Top (hb.basis.repr (hb.basis w * hb.basis w) w * hb.structConst (x * w) y z)
      ((L w : ℤ) + d) := hww.top.mul hdtop
  have hdeg : DegLE (hb.structConst (x * w) (w * y) z) (L w) :=
    (hb.isBound_iff_degLE _).mp hN _ _ _
  rw [hexp] at hdeg
  have hpos : ∀ u ∈ (hb.basis.repr (hb.basis w * hb.basis w)).support,
      PosLead (hb.basis.repr (hb.basis w * hb.basis w) u * hb.structConst (x * u) y z) :=
    fun u _ => (hb.posLead_structConst w w u).mul (hb.posLead_structConst _ _ _)
  have h1 := PosLead.degLE_of_sum hpos hdeg hwmem
  have h2 := hterm.le_of_degLE h1
  omega

end HeckeBasis

/-- **The sandwich property**, without the Hecke algebra: if `L(w_I) ≥ L(w_J)` for every finite
`W_J`, then `ℓ(x w_I y) = ℓ(x) + ℓ(w_I) + ℓ(y)` for `x` without right descents in `I` and `y`
without left descents in `I`. -/
theorem sandwich_of_weights_le (cs : CoxeterSystem M W) (L : WeightFunction cs) {I : Set B} {w : W}
    (hw : IsLongest cs I w) (hmax : ∀ n ∈ longestWeights cs L, n ≤ L w) {x y : W}
    (hx : ∀ i ∈ I, ¬cs.IsRightDescent x i) (hy : ∀ i ∈ I, ¬cs.IsLeftDescent y i) :
    cs.length (x * w * y) = cs.length x + cs.length w + cs.length y := by
  obtain ⟨H, _, _, ⟨hb⟩⟩ := exists_heckeBasis cs L
  exact hb.sandwich_of_isBound hw ((hb.isBound_iff_longestWeights_le _).mpr hmax) hx hy

namespace KLData

variable {hb : HeckeBasis cs L H}

/-- A Kazhdan–Lusztig datum exists iff the numbers `L(w_I)` are bounded. -/
theorem nonempty_iff_bddAbove : Nonempty (KLData hb) ↔ BddAbove (longestWeights cs L) :=
  (nonempty_klData_iff hb).trans hb.bounded_iff_bddAbove_longestWeights

/-- **The a-function in arbitrary rank**: its greatest value is `N_L(W)`. -/
theorem a_isGreatest (D : KLData hb) : IsGreatest (Set.range D.a) (nL cs L) := by
  have hN := hb.sharp_bound_isLeast_of_bddAbove (hb.bounded_iff_bddAbove_longestWeights.mp
    D.bounded)
  obtain ⟨z, hz⟩ := hb.exists_aFun_eq_of_isLeast hN
  refine ⟨⟨z, by rw [D.a_eq]; exact hz⟩, ?_⟩
  rintro _ ⟨z', rfl⟩
  rw [D.a_eq]
  exact hb.aFun_le hN.1 z'

end KLData

end LusztigBound
