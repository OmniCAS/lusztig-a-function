/-
Parabolic compression and the sharp bound (§6 of Q. Tang, *Lusztig's sharp bound for Hecke
algebras*, hexagon:2611.00210).

Let `D` be a bound that is attained by a coefficient `f_{a,y,y}`, with `y` of minimal length
among the `y'` for which some `f_{a',y',y'}` has degree `D`. Suppose that `y = u w_J` for a
finite standard parabolic subgroup `W_J` with longest element `w_J`, that `u` is of minimal
length in `u W_J`, and that `u w_J u⁻¹` is a reduced product (this is the conclusion of
Proposition 5.5 of the paper). Then `D ≤ L(w_J)`.

The argument: with `p_h = f_{a,u,uh}` (`h ∈ W_J`) and `P = ∑ p_h T_h`,

* `deg p_h ≤ D - L(h)` (Lemma 6.2 and Proposition 6.3);
* `f_{a,uk,uh} = [T_h](P T_k)` for `h, k ∈ W_J` (Proposition 6.3);
* some `p_h` has degree `D - L(h)`, and then the support of `h` is `J` (Lemma 6.4);
* the coefficient of `T_{w_J}` in `P^K`, `K = ℓ(w_J) + 1`, has degree at least `K D - L(w_J)`
  (Lemma 6.5), and it is dominated by the coefficient of `T_{u w_J}` in `T_a^K T_u`
  (Proposition 6.6), which is the coefficient of `T_{u w_J u⁻¹}` in `T_a^K` (Lemma 6.7) and has
  degree at most `(K - 1) D`.
-/
import LusztigBound.Sharp.Demazure

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u₁ v₁ w₁

variable {B : Type u₁} {W : Type v₁} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w₁} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-! ### Auxiliary facts on Laurent polynomials and on sums -/

/-- A polynomial with positive leading coefficient and degree `≤ n` has a nonnegative
coefficient of `v^n`. -/
theorem PosLead.coeff_nonneg {p : ℤ[T;T⁻¹]} {n : ℤ} (hp : PosLead p) (hn : DegLE p n) :
    0 ≤ p.coeff n := by
  rcases hp with rfl | ⟨d, hd⟩
  · simp
  rcases eq_or_lt_of_le (hd.le_of_degLE hn) with rfl | hlt
  · exact hd.1.le
  · rw [hd.2 n hlt]

/-- If a sum of polynomials with positive leading coefficients has degree `≤ n` and some
summand has degree `n`, then the sum has degree `n`. -/
theorem PosLead.top_sum {ι : Type*} {s : Finset ι} {f : ι → ℤ[T;T⁻¹]} {n : ℤ}
    (hf : ∀ i ∈ s, PosLead (f i)) (h : DegLE (∑ i ∈ s, f i) n) {i : ι} (hi : i ∈ s)
    (htop : Top (f i) n) : Top (∑ i ∈ s, f i) n := by
  refine ⟨?_, h⟩
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hnn : ∀ j ∈ s, 0 ≤ (f j).coeff n := fun j hj =>
    (hf j hj).coeff_nonneg (PosLead.degLE_of_sum hf h hj)
  exact lt_of_lt_of_le htop.1 (Finset.single_le_sum hnn hi)

/-- Two sums of a function which vanishes on the symmetric difference of the index sets
agree. -/
theorem sum_eq_sum_of_forall_eq_zero {ι A : Type*} [AddCommMonoid A] [DecidableEq ι]
    {S T : Finset ι} {F : ι → A} (h1 : ∀ x ∈ S, x ∉ T → F x = 0)
    (h2 : ∀ x ∈ T, x ∉ S → F x = 0) : ∑ x ∈ S, F x = ∑ x ∈ T, F x := by
  have hS : ∑ x ∈ S, F x = ∑ x ∈ S ∪ T, F x :=
    Finset.sum_subset Finset.subset_union_left fun x hx hxS => by
      rcases Finset.mem_union.mp hx with h | h
      · exact absurd h hxS
      · exact h2 x h hxS
  have hT : ∑ x ∈ T, F x = ∑ x ∈ S ∪ T, F x :=
    Finset.sum_subset Finset.subset_union_right fun x hx hxT => by
      rcases Finset.mem_union.mp hx with h | h
      · exact h1 x h hxT
      · exact absurd h hxT
  rw [hS, hT]

theorem pow_succ_sub_pow_succ {R : Type*} [Ring R] (X Y : R) (n : ℕ) :
    X ^ (n + 1) - Y ^ (n + 1) = X ^ n * (X - Y) + (X ^ n - Y ^ n) * Y := by
  rw [pow_succ, pow_succ, mul_sub, sub_mul]
  abel

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-- `X = ∑_{z ∈ S} [T_z]X · T_z` if the support of `X` is contained in `S`. -/
theorem eq_sum_of_forall_repr_ne_zero (X : H) (S : Finset W)
    (h : ∀ z, hb.basis.repr X z ≠ 0 → z ∈ S) :
    X = ∑ z ∈ S, hb.basis.repr X z • hb.basis z := by
  conv_lhs =>
    rw [← hb.basis.linearCombination_repr X, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_subset (fun z hz => h z (Finsupp.mem_support_iff.mp hz)) fun z _ hz => ?_
  rw [Finsupp.notMem_support_iff.mp hz, zero_smul]

/-- `[T_z](X T_k) = ∑_x [T_x]X · f_{x,k,z}`. -/
theorem repr_mul_basis (X : H) (k z : W) :
    hb.basis.repr (X * hb.basis k) z =
      ∑ x ∈ (hb.basis.repr X).support, hb.basis.repr X x * hb.structConst x k z := by
  conv_lhs =>
    rw [← hb.basis.linearCombination_repr X, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, HeckeBasis.structConst]

/-- `[T_z](T_a X) = ∑_x [T_x]X · f_{a,x,z}`. -/
theorem repr_basis_mul (a : W) (X : H) (z : W) :
    hb.basis.repr (hb.basis a * X) z =
      ∑ x ∈ (hb.basis.repr X).support, hb.basis.repr X x * hb.structConst a x z := by
  conv_lhs =>
    rw [← hb.basis.linearCombination_repr X, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, HeckeBasis.structConst]

/-- The situation of §6 of the paper: `D` is a bound, attained by `f_{a,y,y}` with `y = u w`;
`w` is the longest element of the finite parabolic subgroup `W_J`; `u` is length-additive on
`W_J` (it is the minimal representative of `u W_J`); `u w u⁻¹` is reduced; and `y` has minimal
length among the elements `y'` for which some `f_{a',y',y'}` has degree `D`. -/
structure Compression (D : ℕ) (J : Set B) (u w a : W) : Prop where
  bound : hb.IsBound D
  finite : (parabolic cs J : Set W).Finite
  longest : IsLongest cs J w
  additive : ∀ k ∈ parabolic cs J, cs.length (u * k) = cs.length u + cs.length k
  conj : cs.length (u * w * u⁻¹) = 2 * cs.length u + cs.length w
  top : Top (hb.structConst a (u * w) (u * w)) D
  minimal : ∀ a' y' : W, Top (hb.structConst a' y' y') D → cs.length (u * w) ≤ cs.length y'

namespace Compression

variable {hb} {D : ℕ} {J : Set B} {u w a : W} (c : hb.Compression D J u w a)

include c

/-- The finite set of the elements of `W_J`. -/
noncomputable def elts : Finset W := c.finite.toFinset

theorem mem_elts {h : W} : h ∈ c.elts ↔ h ∈ parabolic cs J := by
  unfold elts
  rw [Set.Finite.mem_toFinset]
  rfl

/-- `T_u T_k = T_{uk}` for `k ∈ W_J`. -/
theorem basis_mul {k : W} (hk : k ∈ parabolic cs J) :
    hb.basis u * hb.basis k = hb.basis (u * k) :=
  hb.basis_mul_basis _ _ (c.additive k hk)

/-- `T_{k⁻¹} T_{u⁻¹} = T_{(uk)⁻¹}` for `k ∈ W_J`. -/
theorem basis_inv_mul {k : W} (hk : k ∈ parabolic cs J) :
    hb.basis k⁻¹ * hb.basis u⁻¹ = hb.basis (u * k)⁻¹ := by
  rw [hb.basis_mul_basis, mul_inv_rev]
  rw [← mul_inv_rev, cs.length_inv, cs.length_inv, cs.length_inv, c.additive k hk]
  ring

/-- `T_h T_k` is supported on `W_J` for `h, k ∈ W_J`. -/
theorem mem_of_structConst_ne_zero {h k z : W} (hh : h ∈ parabolic cs J)
    (hk : k ∈ parabolic cs J) (hz : hb.structConst h k z ≠ 0) : z ∈ parabolic cs J := by
  have h1 := hb.inv_mul_mem_of_structConst_ne_zero hk hz
  have h2 := (parabolic cs J).mul_mem hh h1
  rwa [mul_inv_cancel_left] at h2

/-- **Lemma 6.2.** `deg [T_z](T_u T_h T_{u⁻¹}) ≤ D - L(h)` for `h ∈ W_J`: expand
`T_y T_{y⁻¹} = T_u T_w² T_{u⁻¹} = ∑_h f_{w,w,h} T_u T_h T_{u⁻¹}`. -/
theorem degLE_conj {h : W} (hh : h ∈ parabolic cs J) (z : W) :
    DegLE (hb.basis.repr (hb.basis u * hb.basis h * hb.basis u⁻¹) z) ((D : ℤ) - (L h : ℤ)) := by
  have hy : hb.basis (u * w) = hb.basis u * hb.basis w := (c.basis_mul c.longest.1).symm
  have hyinv : hb.basis (u * w)⁻¹ = hb.basis w * hb.basis u⁻¹ := by
    rw [← c.basis_inv_mul c.longest.1, c.longest.inv_eq]
  have hww : hb.basis w * hb.basis w = ∑ k ∈ c.elts, hb.structConst w w k • hb.basis k :=
    hb.eq_sum_of_forall_repr_ne_zero _ c.elts fun z hz =>
      c.mem_elts.mpr (c.mem_of_structConst_ne_zero c.longest.1 c.longest.1 hz)
  have hexp : hb.basis (u * w) * hb.basis (u * w)⁻¹ =
      ∑ k ∈ c.elts, hb.structConst w w k • (hb.basis u * hb.basis k * hb.basis u⁻¹) := by
    rw [hy, hyinv]
    calc hb.basis u * hb.basis w * (hb.basis w * hb.basis u⁻¹)
        = hb.basis u * (hb.basis w * hb.basis w) * hb.basis u⁻¹ := by simp only [mul_assoc]
      _ = _ := by
        rw [hww, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_smul_comm, smul_mul_assoc]
  have hrepr : hb.structConst (u * w) (u * w)⁻¹ z =
      ∑ k ∈ c.elts, hb.structConst w w k *
        hb.basis.repr (hb.basis u * hb.basis k * hb.basis u⁻¹) z := by
    rw [HeckeBasis.structConst, hexp, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hpc : ∀ k : W, PosLead (hb.basis.repr (hb.basis u * hb.basis k * hb.basis u⁻¹) z) :=
    fun k => ((hb.posCoeff_basis u).mul (hb.posCoeff_basis k)).mul (hb.posCoeff_basis u⁻¹) z
  have hdeg : DegLE (∑ k ∈ c.elts, hb.structConst w w k *
      hb.basis.repr (hb.basis u * hb.basis k * hb.basis u⁻¹) z) D := by
    rw [← hrepr]
    exact (hb.isBound_iff_degLE D).mp c.bound _ _ _
  have hterm := PosLead.degLE_of_sum
    (fun k _ => (hb.posLead_structConst w w k).mul (hpc k)) hdeg (c.mem_elts.mpr hh)
  exact (hb.monicDeg_structConst_longest_right c.longest hh).top.degLE_of_mul (hpc h) hterm

/-- **Proposition 6.3**, the degree estimate: `deg f_{a,u,uh} ≤ D - L(h)` for `h ∈ W_J`,
since `f_{a,u,uh} = [T_{a⁻¹}](T_u T_{h⁻¹} T_{u⁻¹})`. -/
theorem degLE_structConst {h : W} (hh : h ∈ parabolic cs J) :
    DegLE (hb.structConst a u (u * h)) ((D : ℤ) - (L h : ℤ)) := by
  have e : hb.structConst a u (u * h) =
      hb.basis.repr (hb.basis u * hb.basis h⁻¹ * hb.basis u⁻¹) a⁻¹ := by
    unfold HeckeBasis.structConst
    rw [hb.repr_eq_tau' (u * h), ← c.basis_inv_mul hh, hb.repr_eq_tau' a⁻¹, inv_inv]
    calc hb.basis.repr (hb.basis h⁻¹ * hb.basis u⁻¹ * (hb.basis a * hb.basis u)) 1
        = hb.basis.repr (hb.basis h⁻¹ * hb.basis u⁻¹ * hb.basis a * hb.basis u) 1 := by
          simp only [mul_assoc]
      _ = hb.basis.repr (hb.basis u * (hb.basis h⁻¹ * hb.basis u⁻¹ * hb.basis a)) 1 :=
          hb.tau_mul_comm _ _
      _ = hb.basis.repr (hb.basis u * hb.basis h⁻¹ * hb.basis u⁻¹ * hb.basis a) 1 := by
          simp only [mul_assoc]
      _ = hb.basis.repr (hb.basis a * (hb.basis u * hb.basis h⁻¹ * hb.basis u⁻¹)) 1 :=
          hb.tau_mul_comm _ _
  rw [e]
  have h1 := c.degLE_conj ((parabolic cs J).inv_mem hh) a⁻¹
  rwa [L.map_inv cs h] at h1

/-- `f_{uh',k,uh} = f_{h',k,h}` for `h', k, h ∈ W_J`. -/
theorem structConst_coset {h' k h : W} (hh' : h' ∈ parabolic cs J) (hk : k ∈ parabolic cs J)
    (hh : h ∈ parabolic cs J) : hb.structConst (u * h') k (u * h) = hb.structConst h' k h := by
  classical
  have hprod : hb.basis (u * h') * hb.basis k =
      ∑ z ∈ c.elts, hb.structConst h' k z • hb.basis (u * z) := by
    rw [← c.basis_mul hh', mul_assoc]
    conv_lhs =>
      rw [hb.eq_sum_of_forall_repr_ne_zero (hb.basis h' * hb.basis k) c.elts fun z hz =>
        c.mem_elts.mpr (c.mem_of_structConst_ne_zero hh' hk hz)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [mul_smul_comm, c.basis_mul (c.mem_elts.mp hz)]
    rfl
  rw [HeckeBasis.structConst, hprod, map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single h]
  · rw [map_smul, Finsupp.smul_apply, hb.basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
  · intro z _ hzh
    rw [map_smul, Finsupp.smul_apply, hb.basis.repr_self, Finsupp.single_apply,
      ite_eq_right (fun e => hzh (mul_left_cancel e)), smul_zero]
  · intro hnot
    exact absurd (c.mem_elts.mpr hh) hnot

/-- **Proposition 6.3**, the compression identity: for `h, k ∈ W_J`,
`f_{a,uk,uh} = ∑_{h' ∈ W_J} f_{a,u,uh'} f_{h',k,h}`, i.e. `[T_{uh}](T_a T_{uk}) = [T_h](P T_k)`
with `P = ∑_{h'} f_{a,u,uh'} T_{h'}`. -/
theorem structConst_eq_sum {k h : W} (hk : k ∈ parabolic cs J) (hh : h ∈ parabolic cs J) :
    hb.structConst a (u * k) (u * h) =
      ∑ h' ∈ c.elts, hb.structConst a u (u * h') * hb.structConst h' k h := by
  classical
  have h1 : hb.structConst a (u * k) (u * h) =
      hb.basis.repr (hb.basis a * hb.basis u * hb.basis k) (u * h) := by
    unfold HeckeBasis.structConst
    rw [← c.basis_mul hk, mul_assoc]
  rw [h1, hb.repr_mul_basis]
  rw [sum_eq_sum_of_forall_eq_zero (T := c.elts.image (u * ·))
    (F := fun x => hb.basis.repr (hb.basis a * hb.basis u) x * hb.structConst x k (u * h))]
  · rw [Finset.sum_image fun x _ y _ e => mul_left_cancel e]
    refine Finset.sum_congr rfl fun h' hh' => ?_
    rw [c.structConst_coset (c.mem_elts.mp hh') hk hh]
    rfl
  · intro x _ hx
    by_contra hne
    have hf : hb.structConst x k (u * h) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have hmem := hb.inv_mul_mem_of_structConst_ne_zero hk hf
    apply hx
    rw [Finset.mem_image]
    refine ⟨u⁻¹ * x, c.mem_elts.mpr ?_, by rw [mul_inv_cancel_left]⟩
    have h2 := (parabolic cs J).mul_mem hh ((parabolic cs J).inv_mem hmem)
    have e : h * (x⁻¹ * (u * h))⁻¹ = u⁻¹ * x := by group
    rwa [e] at h2
  · intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]

/-- **Lemma 6.4**, first part: some `p_h = f_{a,u,uh}`, `h ∈ W_J`, has degree `D - L(h)`. -/
theorem exists_top_structConst :
    ∃ h ∈ parabolic cs J, Top (hb.structConst a u (u * h)) ((D : ℤ) - (L h : ℤ)) := by
  have hsum := c.structConst_eq_sum c.longest.1 c.longest.1
  have htop := c.top
  rw [hsum] at htop
  obtain ⟨h, hh, hht⟩ := PosLead.exists_top_of_sum
    (fun h' _ => (hb.posLead_structConst a u (u * h')).mul (hb.posLead_structConst h' w w)) htop
  have hhJ := c.mem_elts.mp hh
  exact ⟨h, hhJ, hht.of_mul_monicDeg (c.degLE_structConst hhJ)
    (hb.monicDeg_structConst_longest_left c.longest hhJ) (by ring)⟩

/-- **Lemma 6.4**, second part: if `p_h` has degree `D - L(h)`, then the support of `h` is `J`:
every `s ∈ J` occurs in every reduced word of `h`. Otherwise `h ∈ W_I` with `I ⊊ J`, and
`f_{a,u w_I,u w_I}` would have degree `D` with `u w_I` shorter than `y = u w_J`. -/
theorem mem_of_top_structConst {ω : List B} (hω : cs.IsReduced ω)
    (hh : cs.wordProd ω ∈ parabolic cs J)
    (htop : Top (hb.structConst a u (u * cs.wordProd ω))
      ((D : ℤ) - (L (cs.wordProd ω) : ℤ))) : ∀ s ∈ J, s ∈ ω := by
  intro s₀ hs₀
  by_contra hnot
  -- `I` is the set of the letters of `ω`
  set I : Set B := {s | s ∈ ω} with hI
  have hIJ : I ⊆ J := fun s hs => mem_of_mem_reduced_word cs ω hω hh s hs
  have hhI : cs.wordProd ω ∈ parabolic cs I := wordProd_mem_parabolic cs ω fun s hs => hs
  have hfinI : (parabolic cs I : Set W).Finite := c.finite.subset (parabolic_mono cs hIJ)
  obtain ⟨wI, hwI⟩ := exists_isLongest_of_finite cs hfinI
  have hwIJ : wI ∈ parabolic cs J := parabolic_mono cs hIJ hwI.1
  -- `f_{a,u w_I,u w_I}` has degree `D`
  have hsum := c.structConst_eq_sum hwIJ hwIJ
  have hpos : ∀ h' ∈ c.elts, PosLead (hb.structConst a u (u * h') * hb.structConst h' wI wI) :=
    fun h' _ => (hb.posLead_structConst a u (u * h')).mul (hb.posLead_structConst h' wI wI)
  have hdeg : DegLE (∑ h' ∈ c.elts, hb.structConst a u (u * h') * hb.structConst h' wI wI) D := by
    rw [← hsum]
    exact (hb.isBound_iff_degLE D).mp c.bound _ _ _
  have hterm : Top (hb.structConst a u (u * cs.wordProd ω) *
      hb.structConst (cs.wordProd ω) wI wI) D := by
    have h := htop.mul (hb.monicDeg_structConst_longest_left hwI hhI).top
    rwa [show (D : ℤ) - (L (cs.wordProd ω) : ℤ) + (L (cs.wordProd ω) : ℤ) = D by ring] at h
  have htopI : Top (hb.structConst a (u * wI) (u * wI)) D := by
    rw [hsum]
    exact PosLead.top_sum hpos hdeg (c.mem_elts.mpr hh) hterm
  -- minimality of `y = u w`
  have hmin := c.minimal a (u * wI) htopI
  rw [c.additive w c.longest.1, c.additive wI hwIJ] at hmin
  -- so `w_I` is a longest element of `W_J`, and `s₀` is one of its right descents
  have hlong : IsLongest cs J wI := ⟨hwIJ, fun k hk => (c.longest.2 k hk).trans (by omega)⟩
  have hdesc := hlong.isRightDescent hs₀
  have hs₀I : s₀ ∈ I := by
    by_contra h
    exact not_isRightDescent_of_mem_parabolic cs hwI.1 h hdesc
  exact hnot hs₀I

/-- **Lemma 6.7.** `[T_{uw}](X T_u) = [T_{u w u⁻¹}] X`. -/
theorem repr_mul_basis_eq (X : H) :
    hb.basis.repr (X * hb.basis u) (u * w) = hb.basis.repr X (u * w * u⁻¹) := by
  have hlen : cs.length (u * (u * w)⁻¹) = cs.length u + cs.length (u * w)⁻¹ := by
    have e : u * (u * w)⁻¹ = (u * w * u⁻¹)⁻¹ := by group
    rw [e, cs.length_inv, cs.length_inv, c.conj, c.additive w c.longest.1]
    ring
  have e : (u * w * u⁻¹)⁻¹ = u * (u * w)⁻¹ := by group
  rw [hb.repr_eq_tau' (u * w), hb.repr_eq_tau' (u * w * u⁻¹), e, ← hb.basis_mul_basis _ _ hlen,
    mul_assoc (hb.basis u), ← mul_assoc (hb.basis (u * w)⁻¹)]
  exact hb.tau_mul_comm _ _

/-- The element `P = ∑_{h ∈ W_J} f_{a,u,uh} T_h`. -/
noncomputable def P : H :=
  ∑ h ∈ c.elts, hb.structConst a u (u * h) • hb.basis h

theorem repr_P (z : W) : hb.basis.repr c.P z =
    @ite _ (z ∈ parabolic cs J) (Classical.propDecidable _) (hb.structConst a u (u * z)) 0 := by
  classical
  unfold P
  rw [map_sum, Finsupp.finsetSum_apply]
  by_cases hz : z ∈ parabolic cs J
  · rw [ite_eq_left hz, Finset.sum_eq_single z]
    · rw [map_smul, Finsupp.smul_apply, hb.basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one]
    · intro h _ hhz
      rw [map_smul, Finsupp.smul_apply, hb.basis.repr_self, Finsupp.single_apply,
        ite_eq_right hhz, smul_zero]
    · intro hnot
      exact absurd (c.mem_elts.mpr hz) hnot
  · rw [ite_eq_right hz]
    refine Finset.sum_eq_zero fun h hh => ?_
    have hne : h ≠ z := fun e => hz (e ▸ c.mem_elts.mp hh)
    rw [map_smul, Finsupp.smul_apply, hb.basis.repr_self, Finsupp.single_apply,
      ite_eq_right hne, smul_zero]

theorem posCoeff_P : hb.PosCoeff c.P :=
  PosCoeff.sum fun h _ => PosCoeff.smul (hb.posLead_structConst a u (u * h)) (hb.posCoeff_basis h)

/-- `X` is supported on `W_J`. -/
def SuppJ (X : H) : Prop :=
  ∀ z, hb.basis.repr X z ≠ 0 → z ∈ parabolic cs J

omit c in
theorem SuppJ.mul {J : Set B} {X Y : H} (hX : SuppJ (hb := hb) (J := J) X)
    (hY : SuppJ (hb := hb) (J := J) Y) : SuppJ (hb := hb) (J := J) (X * Y) := by
  intro z hz
  rw [hb.repr_mul] at hz
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨y, hy, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hf : hb.structConst x y z ≠ 0 := fun h0 => hne' (by rw [h0, mul_zero])
  have hxJ := hX x (Finsupp.mem_support_iff.mp hx)
  have hyJ := hY y (Finsupp.mem_support_iff.mp hy)
  have h1 := hb.inv_mul_mem_of_structConst_ne_zero hyJ hf
  have h2 := (parabolic cs J).mul_mem hxJ h1
  rwa [mul_inv_cancel_left] at h2

theorem suppJ_P : SuppJ (hb := hb) (J := J) c.P := by
  classical
  intro z hz
  by_contra hnot
  rw [c.repr_P, ite_eq_right hnot] at hz
  exact hz rfl

theorem suppJ_P_pow (n : ℕ) : SuppJ (hb := hb) (J := J) (c.P ^ (n + 1)) := by
  induction n with
  | zero =>
    rw [pow_one]
    exact c.suppJ_P
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul c.suppJ_P

/-- `[T_h](P Y) = ∑_{h' ∈ W_J} [T_{h'}]Y · f_{a,uh',uh}` for `Y` supported on `W_J` and
`h ∈ W_J`. -/
theorem repr_P_mul {Y : H} (hY : SuppJ (hb := hb) (J := J) Y) {h : W}
    (hh : h ∈ parabolic cs J) :
    hb.basis.repr (c.P * Y) h =
      ∑ h' ∈ c.elts, hb.basis.repr Y h' * hb.structConst a (u * h') (u * h) := by
  classical
  have hYsum : Y = ∑ h' ∈ c.elts, hb.basis.repr Y h' • hb.basis h' :=
    hb.eq_sum_of_forall_repr_ne_zero Y c.elts fun z hz => c.mem_elts.mpr (hY z hz)
  conv_lhs => rw [hYsum]
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun h' hh' => ?_
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul,
    c.structConst_eq_sum (c.mem_elts.mp hh') hh]
  congr 1
  unfold P
  rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun h'' _ => ?_
  rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

/-- **Proposition 6.6** (comparison of powers): for `h ∈ W_J`, the coefficient of `T_{uh}` in
`T_a^{n+1} T_u` minus the coefficient of `T_h` in `P^{n+1}` is zero or has a positive leading
coefficient. -/
theorem posLead_sub (n : ℕ) : ∀ h ∈ parabolic cs J,
    PosLead (hb.basis.repr (hb.basis a ^ (n + 1) * hb.basis u) (u * h) -
      hb.basis.repr (c.P ^ (n + 1)) h) := by
  classical
  induction n with
  | zero =>
    intro h hh
    rw [pow_one, pow_one, c.repr_P, ite_eq_left hh]
    have e : hb.basis.repr (hb.basis a * hb.basis u) (u * h) = hb.structConst a u (u * h) := rfl
    rw [e, sub_self]
    exact posLead_zero
  | succ n ih =>
    intro h hh
    set X : H := hb.basis a ^ (n + 1) * hb.basis u with hX
    have hXpos : hb.PosCoeff X := ((hb.posCoeff_basis a).pow (n + 1)).mul (hb.posCoeff_basis u)
    have e1 : hb.basis a ^ (n + 1 + 1) * hb.basis u = hb.basis a * X := by
      rw [hX, pow_succ', mul_assoc]
    have e2 : c.P ^ (n + 1 + 1) = c.P * c.P ^ (n + 1) := pow_succ' _ _
    rw [e1, e2, hb.repr_basis_mul, c.repr_P_mul (c.suppJ_P_pow n) hh]
    -- split the sum over the support of `X` according to membership in `u W_J`
    set F : W → ℤ[T;T⁻¹] := fun x => hb.basis.repr X x * hb.structConst a x (u * h) with hF
    have hFpos : ∀ x, PosLead (F x) := fun x =>
      (hXpos x).mul (hb.posLead_structConst a x (u * h))
    have hsplit : ∑ x ∈ (hb.basis.repr X).support, F x =
        ∑ h' ∈ c.elts, F (u * h') +
          ∑ x ∈ (hb.basis.repr X).support.filter (· ∉ c.elts.image (u * ·)), F x := by
      rw [← Finset.sum_filter_add_sum_filter_not (hb.basis.repr X).support
        (· ∈ c.elts.image (u * ·))]
      congr 1
      rw [← Finset.sum_image (f := F) (g := (u * ·)) fun x _ y _ e => mul_left_cancel e]
      refine sum_eq_sum_of_forall_eq_zero ?_ ?_
      · intro x hx hx'
        exact absurd (Finset.mem_filter.mp hx).2 hx'
      · intro x hx hx'
        have hns : x ∉ (hb.basis.repr X).support := fun hs =>
          hx' (Finset.mem_filter.mpr ⟨hs, hx⟩)
        rw [hF]
        show hb.basis.repr X x * hb.structConst a x (u * h) = 0
        rw [Finsupp.notMem_support_iff.mp hns, zero_mul]
    rw [hsplit]
    have hdiff : (∑ h' ∈ c.elts, F (u * h') +
          ∑ x ∈ (hb.basis.repr X).support.filter (· ∉ c.elts.image (u * ·)), F x) -
        ∑ h' ∈ c.elts, hb.basis.repr (c.P ^ (n + 1)) h' * hb.structConst a (u * h') (u * h) =
        ∑ h' ∈ c.elts, (hb.basis.repr X (u * h') - hb.basis.repr (c.P ^ (n + 1)) h') *
            hb.structConst a (u * h') (u * h) +
          ∑ x ∈ (hb.basis.repr X).support.filter (· ∉ c.elts.image (u * ·)), F x := by
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [hF]
      ring
    rw [hdiff]
    refine PosLead.add (PosLead.sum fun h' hh' => ?_) (PosLead.sum fun x _ => hFpos x)
    exact (ih h' (c.mem_elts.mp hh')).mul (hb.posLead_structConst a (u * h') (u * h))

/-- The conclusion of §6: `D ≤ L(w_J)`. -/
theorem le : D ≤ L w := by
  classical
  obtain ⟨h, hh, htop⟩ := c.exists_top_structConst
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced h
  have h1 : ∀ s ∈ ω, s ∈ J := mem_of_mem_reduced_word cs ω hω hh
  have h2 : ∀ s ∈ J, s ∈ ω := c.mem_of_top_structConst hω hh htop
  set K : ℕ := cs.length w + 1 with hK
  set p : ℤ[T;T⁻¹] := hb.structConst a u (u * cs.wordProd ω) with hp
  -- the coefficient of `T_w` in `(p T_h)^K` has degree `K D - L(w)`
  have hmon := hb.monicDeg_repr_basis_pow c.longest hω h1 h2
  have hpK : Top (p ^ K) ((K : ℤ) * ((D : ℤ) - (L (cs.wordProd ω) : ℤ))) := htop.pow K
  have hlow : Top (hb.basis.repr ((p • hb.basis (cs.wordProd ω)) ^ K) w)
      ((K : ℤ) * (D : ℤ) - (L w : ℤ)) := by
    rw [smul_pow, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := hpK.mul hmon.top
    rwa [show (K : ℤ) * ((D : ℤ) - (L (cs.wordProd ω) : ℤ)) +
      (((cs.length w + 1 : ℕ) : ℤ) * (L (cs.wordProd ω) : ℤ) - (L w : ℤ)) =
      (K : ℤ) * (D : ℤ) - (L w : ℤ) by rw [hK]; push_cast; ring] at h
  -- `P^K - (p T_h)^K` has coefficients with positive leading coefficients
  have hYpos : hb.PosCoeff (p • hb.basis (cs.wordProd ω)) :=
    PosCoeff.smul (hb.posLead_structConst _ _ _) (hb.posCoeff_basis _)
  have hdiffP : hb.PosCoeff (c.P - p • hb.basis (cs.wordProd ω)) := by
    have e : c.P - p • hb.basis (cs.wordProd ω) =
        ∑ h' ∈ c.elts.erase (cs.wordProd ω), hb.structConst a u (u * h') • hb.basis h' := by
      unfold P
      rw [← Finset.add_sum_erase c.elts _ (c.mem_elts.mpr hh), add_sub_cancel_left]
    rw [e]
    exact PosCoeff.sum fun h' _ =>
      PosCoeff.smul (hb.posLead_structConst a u (u * h')) (hb.posCoeff_basis h')
  have hpow : ∀ n : ℕ, hb.PosCoeff (c.P ^ n - (p • hb.basis (cs.wordProd ω)) ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, sub_self]
      exact hb.posCoeff_zero
    | succ n ih =>
      rw [pow_succ_sub_pow_succ]
      exact ((c.posCoeff_P.pow n).mul hdiffP).add (ih.mul hYpos)
  -- the coefficient of `T_{uw}` in `T_a^K T_u`
  set Cf : ℤ[T;T⁻¹] := hb.basis.repr (hb.basis a ^ K * hb.basis u) (u * w) with hCf
  have hCdeg : DegLE Cf ((cs.length w : ℤ) * (D : ℤ)) := by
    rw [hCf, c.repr_mul_basis_eq]
    exact hb.degCoeff_basis_pow c.bound a (cs.length w) _
  have hsplit : Cf = hb.basis.repr ((p • hb.basis (cs.wordProd ω)) ^ K) w +
      ((hb.basis.repr (c.P ^ K) w - hb.basis.repr ((p • hb.basis (cs.wordProd ω)) ^ K) w) +
        (Cf - hb.basis.repr (c.P ^ K) w)) := by ring
  have hR1 : PosLead (hb.basis.repr (c.P ^ K) w -
      hb.basis.repr ((p • hb.basis (cs.wordProd ω)) ^ K) w) := by
    have h := hpow K w
    rwa [map_sub, Finsupp.sub_apply] at h
  have hR2 : PosLead (Cf - hb.basis.repr (c.P ^ K) w) := c.posLead_sub (cs.length w) w c.longest.1
  rw [hsplit] at hCdeg
  have hfinal := hlow.le_of_degLE (hlow.posLead.degLE_of_add (hR1.add hR2) hCdeg)
  rw [hK] at hfinal
  push_cast at hfinal
  have : (D : ℤ) ≤ (L w : ℤ) := by linarith
  exact_mod_cast this

end Compression

end HeckeBasis

end LusztigBound
