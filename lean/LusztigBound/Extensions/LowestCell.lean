/-
The top coefficients `Γ(x,y,z)` of the `h_{x,y,z}` and the lowest two-sided cell, for any
positive weight and any rank: the arguments of N. Xi (*Lusztig's a-function for Coxeter groups
with complete graphs*, 1.4(b)–(d), Theorem 1.5, Corollary 1.6; `L = ℓ`, assuming the sharp
bound), carried out for general `L`, with Lusztig's sharp bound.

Let `D` be a Kazhdan–Lusztig datum, `N = N_L(W)` (the least bound, by `Extensions/LocalBound.lean`)
and `Γ(x,y,z)` the coefficient of `v^N` in `h_{x,y,z}`.

* `top_coeff_eq`: `Γ(x,y,z)` is the coefficient of `v^N` in `f_{x,y,z}`, and `Γ(x,y,z) ≥ 0`.
* `top_coeff_symm`: `Γ(x,y,z) = Γ(y,z⁻¹,x⁻¹) = Γ(y⁻¹,x⁻¹,z⁻¹)`.
* `top_coeff_ne_zero`: if `Γ(x,y,z) ≠ 0`, then `a(x) = a(y) = a(z) = N`, `x ∼_R z`, `y ∼_L z`,
  `x ∼_L y⁻¹`.
* `lowest_left_cell`: for the longest element `w₀` of a finite `W_J` with `L(w₀) = N`,
  `u ∼_L w₀` iff `u = x w₀` with `x` minimal in `x W_J`.
* `lowest_two_sided_cell`: `w₀ ≤_LR w` for all `w`, and `a(z) = N` implies `z ∼_LR w₀`.

Facts supplied on the way: `c_s c_w = c_{sw} + (lower terms)` for `sw > w`
(`HeckeBasis.klStructConst_simple_of_not_isLeftDescent`), hence `ab ≤_L b` and `ab ≤_R a` when
`ℓ(ab) = ℓ(a) + ℓ(b)`; and `x ≤_L y` implies that every right descent of `y` is one of `x`
(Lusztig 8.6; `KLData.isRightDescent_of_leL`).
-/
import LusztigBound.Extensions.LocalBound

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-- `vT n` is `v^n ∈ 𝒜 = ℤ[v, v⁻¹]`. -/
local notation "vT" => (LaurentPolynomial.T : ℤ → ℤ[T;T⁻¹])

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-! ### Triangularity -/

/-- An element of `H_{<n}` has no coordinate at `c_u` for `ℓ(u) ≥ n`. -/
theorem klBasis_repr_eq_zero_of_mem_low : ∀ (n : ℕ) {X : H}, X ∈ hb.low n →
    ∀ u : W, n ≤ cs.length u → hb.klBasis.repr X u = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro X hX u _
    have h0 : X = 0 := hb.low_induction (p := fun X => X = 0)
      (fun y hy => absurd hy (Nat.not_lt_zero _)) rfl
      (fun a b ha hb' => by rw [ha, hb', add_zero]) (fun a x hx => by rw [hx, smul_zero]) hX
    rw [h0, map_zero, Finsupp.zero_apply]
  | succ n ih =>
    intro X hX u hu
    refine hb.low_induction (p := fun X => hb.klBasis.repr X u = 0) ?_ ?_ ?_ ?_ hX
    · intro y hy
      have e : hb.basis y = hb.kl y - (hb.kl y - hb.basis y) := by abel
      have hyu : y ≠ u := by
        rintro rfl
        omega
      rw [e, map_sub, Finsupp.sub_apply, hb.klBasis_repr_kl, Finsupp.single_apply,
        ite_eq_right hyu,
        ih (hb.low_mono (by omega : cs.length y ≤ n) (hb.kl_sub_basis_mem_low y)) u (by omega),
        sub_zero]
    · rw [map_zero, Finsupp.zero_apply]
    · intro a b ha hb'
      rw [map_add, Finsupp.add_apply, ha, hb', add_zero]
    · intro a x hx
      rw [map_smul, Finsupp.smul_apply, hx, smul_zero]

/-- `c_w ∈ H_{<ℓ(w)+1}`. -/
theorem kl_mem_low (w : W) : hb.kl w ∈ hb.low (cs.length w + 1) := by
  have e : hb.kl w = (hb.kl w - hb.basis w) + hb.basis w := by abel
  rw [e]
  exact Submodule.add_mem _ (hb.low_mono (by omega) (hb.kl_sub_basis_mem_low w))
    (hb.basis_mem_low (by omega))

/-- **Lusztig 6.6(c)**: if `sw > w`, the coordinate of `c_s c_w` at `c_{sw}` is `1`. -/
theorem klStructConst_simple_of_not_isLeftDescent {w : W} {i : B}
    (hd : ¬cs.IsLeftDescent w i) :
    hb.klStructConst (cs.simple i) w (cs.simple i * w) = 1 := by
  have hlen : cs.length (cs.simple i * w) = cs.length w + 1 := cs.not_isLeftDescent_iff.mp hd
  have e1 : hb.basis (cs.simple i) * hb.basis w = hb.basis (cs.simple i * w) :=
    hb.basis_mul_basis _ _ (by rw [cs.length_simple]; omega)
  have hmem : hb.kl (cs.simple i) * hb.kl w - hb.basis (cs.simple i * w) ∈
      hb.low (cs.length (cs.simple i * w)) := by
    rw [hb.kl_simple i, add_mul, smul_mul_assoc, one_mul]
    have e : hb.basis (cs.simple i) * hb.kl w + vT (-(L (cs.simple i) : ℤ)) • hb.kl w -
        hb.basis (cs.simple i * w) = hb.basis (cs.simple i) * (hb.kl w - hb.basis w) +
          vT (-(L (cs.simple i) : ℤ)) • hb.kl w := by
      rw [mul_sub, e1]
      abel
    rw [e, hlen]
    exact Submodule.add_mem _ (hb.simple_mul_mem_low (hb.kl_sub_basis_mem_low w) i)
      (Submodule.smul_mem _ _ (hb.kl_mem_low w))
  unfold klStructConst
  have e : hb.kl (cs.simple i) * hb.kl w = hb.kl (cs.simple i * w) +
      ((hb.kl (cs.simple i) * hb.kl w - hb.basis (cs.simple i * w)) -
        (hb.kl (cs.simple i * w) - hb.basis (cs.simple i * w))) := by abel
  rw [e, map_add, Finsupp.add_apply, hb.klBasis_repr_kl, Finsupp.single_eq_same,
    hb.klBasis_repr_eq_zero_of_mem_low _
      (Submodule.sub_mem _ hmem (hb.kl_sub_basis_mem_low _)) _ le_rfl, add_zero]

/-! ### Structure constants -/

/-- Some `f_{a,b,z}` is non-zero (`T_a T_b` is a unit). -/
theorem exists_structConst_ne_zero (a b : W) : ∃ z, hb.structConst a b z ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : hb.basis a * hb.basis b = 0 :=
    hb.basis.repr.injective (by rw [map_zero]; exact Finsupp.ext hall)
  have hunit := (hb.isUnit_basis a).mul (hb.isUnit_basis b)
  rw [h0, isUnit_zero_iff] at hunit
  have h1 := congrArg (fun X => hb.basis.repr X 1) hunit
  simp only [map_zero, Finsupp.zero_apply] at h1
  rw [← hb.basis_one, hb.basis.repr_self, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1.symm

/-- `f_{x,yu,c} = ∑_d f_{x,y,d} f_{d,u,c}` when `ℓ(yu) = ℓ(y) + ℓ(u)`. -/
theorem structConst_mul_right {y u : W} (hlen : cs.length (y * u) = cs.length y + cs.length u)
    (x c : W) :
    hb.structConst x (y * u) c = ∑ d ∈ (hb.basis.repr (hb.basis x * hb.basis y)).support,
      hb.structConst x y d * hb.structConst d u c := by
  unfold HeckeBasis.structConst
  rw [← hb.basis_mul_basis _ _ hlen, ← mul_assoc]
  conv_lhs => rw [← hb.basis.linearCombination_repr (hb.basis x * hb.basis y),
    Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The coefficient of `v^N` in a structure constant is `≥ 0` if `N` is a bound. -/
theorem coeff_structConst_nonneg {N : ℕ} (hN : hb.IsBound N) (x y z : W) :
    0 ≤ (hb.structConst x y z).coeff (N : ℤ) := by
  rcases hb.posLead_structConst x y z with h0 | ⟨d, hd⟩
  · rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · have hdN : d ≤ N := hd.le_of_degLE ((hb.isBound_iff_degLE _).mp hN x y z)
    rcases eq_or_lt_of_le hdN with rfl | hlt
    · exact hd.1.le
    · rw [hd.2 _ hlt]

/-- If `N` is a bound and a sum of polynomials with positive leading coefficients has degree
`≤ N`, and one of its terms has degree `N`, then its coefficient of `v^N` is non-zero. -/
theorem coeff_sum_ne_zero_of_top {ι : Type*} {s : Finset ι} {g : ι → ℤ[T;T⁻¹]} {N : ℤ}
    (hg : ∀ i ∈ s, PosLead (g i)) (hdeg : DegLE (∑ i ∈ s, g i) N) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (htop : Top (g i₀) N) : (∑ i ∈ s, g i).coeff N ≠ 0 := by
  classical
  rw [← Finset.add_sum_erase s g hi₀] at hdeg ⊢
  have hrest : PosLead (∑ i ∈ s.erase i₀, g i) :=
    PosLead.sum fun i hi => hg i (Finset.mem_of_mem_erase hi)
  exact (htop.add_of_degLE hrest hdeg).1.ne'

end HeckeBasis

namespace KLData

variable {hb : HeckeBasis cs L H} (D : KLData hb)

/-! ### Relations from length-additive products -/

theorem arrowL_simple_mul {w : W} {i : B} (hd : ¬cs.IsLeftDescent w i) :
    D.arrowL (cs.simple i * w) w :=
  ⟨i, by rw [D.h_apply, hb.klStructConst_simple_of_not_isLeftDescent hd]; exact one_ne_zero⟩

/-- If `ℓ(ab) = ℓ(a) + ℓ(b)`, then `ab ≤_L b`. -/
theorem leL_mul : ∀ (n : ℕ) (a b : W), cs.length a = n →
    cs.length (a * b) = cs.length a + cs.length b → D.leL (a * b) b := by
  intro n
  induction n with
  | zero =>
    intro a b ha _
    rw [cs.length_eq_zero_iff] at ha
    subst ha
    rw [one_mul]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro a b ha hab
    have ha1 : a ≠ 1 := by
      rintro rfl
      rw [cs.length_one] at ha
      omega
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one ha1
    have ha' : cs.length (cs.simple i * a) = n := by
      have := cs.isLeftDescent_iff.mp hi
      omega
    have e : a * b = cs.simple i * (cs.simple i * a * b) := by
      rw [← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    have h2 : cs.length (a * b) ≤ 1 + cs.length (cs.simple i * a * b) := by
      have h3 := cs.length_mul_le (cs.simple i) (cs.simple i * a * b)
      rw [cs.length_simple, ← e] at h3
      exact h3
    have h4 := cs.length_mul_le (cs.simple i * a) b
    have hab' : cs.length (cs.simple i * a * b) = cs.length (cs.simple i * a) + cs.length b := by
      omega
    have hnd : ¬cs.IsLeftDescent (cs.simple i * a * b) i := by
      rw [cs.not_isLeftDescent_iff, ← e]
      omega
    rw [e]
    exact Relation.ReflTransGen.head (D.arrowL_simple_mul hnd) (ih _ b ha' hab')

/-- If `ℓ(ab) = ℓ(a) + ℓ(b)`, then `ab ≤_R a`. -/
theorem leR_mul {a b : W} (h : cs.length (a * b) = cs.length a + cs.length b) :
    D.leR (a * b) a := by
  have h1 : cs.length (b⁻¹ * a⁻¹) = cs.length b⁻¹ + cs.length a⁻¹ := by
    rw [← mul_inv_rev, cs.length_inv, cs.length_inv, cs.length_inv, h]
    omega
  have h2 := (D.leL_inv _ _).mp (D.leL_mul _ b⁻¹ a⁻¹ rfl h1)
  simp only [mul_inv_rev, inv_inv] at h2
  exact h2

/-! ### Descents along the preorders (Lusztig 8.6) -/

theorem isLeftDescent_of_arrowR {x y : W} (h : D.arrowR x y) {s : B}
    (hs : cs.IsLeftDescent y s) : cs.IsLeftDescent x s := by
  obtain ⟨i, hi⟩ := h
  by_contra hx
  apply hi
  rw [D.h_apply]
  unfold HeckeBasis.klStructConst
  refine hb.klBasis_repr_eq_zero_of_simple_mul_eq ?_ hx
  rw [← mul_assoc, hb.simple_mul_kl_of_isLeftDescent hs, smul_mul_assoc]

/-- If `x ≤_R y`, every left descent of `y` is one of `x`. -/
theorem isLeftDescent_of_leR {x y : W} (h : D.leR x y) {s : B} (hs : cs.IsLeftDescent y s) :
    cs.IsLeftDescent x s := by
  unfold KLData.leR at h
  revert hs
  induction h with
  | refl => exact id
  | tail _ hcb ih => exact fun hb' => ih (D.isLeftDescent_of_arrowR hcb hb')

/-- **Lusztig 8.6**: if `x ≤_L y`, every right descent of `y` is one of `x`. -/
theorem isRightDescent_of_leL {x y : W} (h : D.leL x y) {s : B} (hs : cs.IsRightDescent y s) :
    cs.IsRightDescent x s := by
  have h' := (D.leL_inv x y).mp h
  rw [← cs.isLeftDescent_inv_iff] at hs ⊢
  exact D.isLeftDescent_of_leR h' hs

theorem leLR_trans {x y z : W} (h1 : D.leLR x y) (h2 : D.leLR y z) : D.leLR x z :=
  Relation.ReflTransGen.trans h1 h2

/-! ### The top coefficients `Γ(x,y,z)` -/

include D in
theorem isBound_nL : hb.IsBound (nL cs L) :=
  (hb.sharp_bound_isLeast_of_bddAbove (hb.bounded_iff_bddAbove_longestWeights.mp D.bounded)).1

/-- `Γ(x,y,z)` is the coefficient of `v^N` in `f_{x,y,z}`, and it is `≥ 0`. -/
theorem top_coeff_eq (x y z : W) :
    (D.h x y z).coeff (nL cs L : ℤ) = (hb.structConst x y z).coeff (nL cs L : ℤ) ∧
      0 ≤ (D.h x y z).coeff (nL cs L : ℤ) := by
  have e : (D.h x y z).coeff (nL cs L : ℤ) = (hb.structConst x y z).coeff (nL cs L : ℤ) := by
    rw [D.h_apply]
    exact hb.coeff_klStructConst_eq D.isBound_nL x y z
  exact ⟨e, by rw [e]; exact hb.coeff_structConst_nonneg D.isBound_nL x y z⟩

/-- `Γ(x,y,z) = Γ(y,z⁻¹,x⁻¹) = Γ(y⁻¹,x⁻¹,z⁻¹)`. -/
theorem top_coeff_symm (x y z : W) :
    (D.h x y z).coeff (nL cs L : ℤ) = (D.h y z⁻¹ x⁻¹).coeff (nL cs L : ℤ) ∧
      (D.h x y z).coeff (nL cs L : ℤ) = (D.h y⁻¹ x⁻¹ z⁻¹).coeff (nL cs L : ℤ) :=
  ⟨by rw [(D.top_coeff_eq x y z).1, (D.top_coeff_eq y z⁻¹ x⁻¹).1, hb.structConst_cyclic],
    by rw [D.h_inv x y z]⟩

/-- If `Γ(x,y,z) ≠ 0`, then `a(x) = a(y) = a(z) = N`, `x ∼_R z`, `y ∼_L z` and `x ∼_L y⁻¹`. -/
theorem top_coeff_ne_zero {x y z : W} (h : (D.h x y z).coeff (nL cs L : ℤ) ≠ 0) :
    D.a x = nL cs L ∧ D.a y = nL cs L ∧ D.a z = nL cs L ∧ D.eqvR x z ∧ D.eqvL y z ∧
      D.eqvL x y⁻¹ := by
  have haz : ∀ {p q r : W}, (D.h p q r).coeff (nL cs L : ℤ) ≠ 0 → D.a r = nL cs L :=
    fun hc => le_antisymm (D.a_le_of_isBound D.isBound_nL _)
      (by exact_mod_cast D.a_bound _ _ _ _ hc)
  have hne : ∀ {p q r : W}, (D.h p q r).coeff (nL cs L : ℤ) ≠ 0 → D.h p q r ≠ 0 :=
    fun hc h0 => hc (by rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  have h2 : (D.h y z⁻¹ x⁻¹).coeff (nL cs L : ℤ) ≠ 0 := by
    rwa [← (D.top_coeff_symm x y z).1]
  have h3 : (D.h z⁻¹ x y⁻¹).coeff (nL cs L : ℤ) ≠ 0 := by
    have e := (D.top_coeff_symm y z⁻¹ x⁻¹).1
    rw [inv_inv] at e
    rwa [← e]
  obtain ⟨r1, l1⟩ := D.le_of_h_ne_zero (hne h)
  obtain ⟨r2, l2⟩ := D.le_of_h_ne_zero (hne h2)
  obtain ⟨r3, l3⟩ := D.le_of_h_ne_zero (hne h3)
  refine ⟨?_, ?_, haz h, ⟨?_, r1⟩, ⟨?_, l1⟩, ⟨?_, l3⟩⟩
  · rw [← D.a_inv]
    exact haz h2
  · rw [← D.a_inv]
    exact haz h3
  · have e := (D.leL_inv x⁻¹ z⁻¹).mp l2
    rwa [inv_inv, inv_inv] at e
  · have e := (D.leR_inv y⁻¹ z⁻¹).mp r3
    rwa [inv_inv, inv_inv] at e
  · have e := (D.leR_inv x⁻¹ y).mp r2
    rwa [inv_inv] at e

/-! ### The lowest two-sided cell -/

variable {J : Set B} {w₀ : W}

/-- For `x = y w₀` with `y` minimal in `y W_J`, `f_{x⁻¹,x,w₀}` has the term `v^{L(w₀)}`:
`T_{x⁻¹} T_x = T_{w₀} (T_{y⁻¹} T_y) T_{w₀}`, `T_{y⁻¹} T_y = 1 + P` with `P` having coefficients
with positive leading coefficients, and `f_{w₀,w₀,w₀}` is monic of degree `L(w₀)`. -/
theorem top_coeff_inv_mul_ne_zero (hw₀ : IsLongest cs J w₀) (hN : L w₀ = nL cs L) {y : W}
    (hy : ∀ i ∈ J, ¬cs.IsRightDescent y i) :
    (D.h (y * w₀)⁻¹ (y * w₀) w₀).coeff (nL cs L : ℤ) ≠ 0 := by
  classical
  rw [(D.top_coeff_eq _ _ _).1]
  have hyw : cs.length (y * w₀) = cs.length y + cs.length w₀ :=
    length_mul_of_forall_not_isRightDescent cs hy hw₀.1
  have hwy : cs.length (w₀ * y⁻¹) = cs.length w₀ + cs.length y⁻¹ := by
    have e : w₀ * y⁻¹ = (y * w₀)⁻¹ := by rw [mul_inv_rev, hw₀.inv_eq]
    rw [e, cs.length_inv, cs.length_inv, hyw]
    omega
  have hTx : hb.basis (y * w₀) = hb.basis y * hb.basis w₀ := (hb.basis_mul_basis _ _ hyw).symm
  have hTx' : hb.basis (y * w₀)⁻¹ = hb.basis w₀ * hb.basis y⁻¹ := by
    rw [hb.basis_mul_basis _ _ hwy, mul_inv_rev, hw₀.inv_eq]
  -- `T_{y⁻¹} T_y = 1 + P`
  set P := hb.basis y⁻¹ * hb.basis y - 1 with hP
  have hPpos : hb.PosCoeff P := by
    intro z
    rw [hP, map_sub, Finsupp.sub_apply, ← hb.basis_one, hb.basis.repr_self, Finsupp.single_apply]
    by_cases hz : (1 : W) = z
    · subst hz
      rw [ite_eq_left rfl, hb.tau_basis_mul_basis, inv_inv, ite_eq_left rfl, sub_self]
      exact posLead_zero
    · rw [ite_eq_right hz, sub_zero]
      exact hb.posLead_structConst _ _ _
  have e : hb.basis (y * w₀)⁻¹ * hb.basis (y * w₀) =
      hb.basis w₀ * hb.basis w₀ + hb.basis w₀ * P * hb.basis w₀ := by
    rw [hTx, hTx', hP]
    noncomm_ring
  have hww : MonicDeg (hb.structConst w₀ w₀ w₀) (L w₀) :=
    hb.monicDeg_structConst_longest_mid hw₀ hw₀.1
  have hrest : PosLead (hb.basis.repr (hb.basis w₀ * P * hb.basis w₀) w₀) :=
    (((hb.posCoeff_basis w₀).mul hPpos).mul (hb.posCoeff_basis w₀)) w₀
  have hsum : hb.structConst (y * w₀)⁻¹ (y * w₀) w₀ =
      hb.structConst w₀ w₀ w₀ + hb.basis.repr (hb.basis w₀ * P * hb.basis w₀) w₀ := by
    unfold HeckeBasis.structConst
    rw [e, map_add, Finsupp.add_apply]
  have hdeg : DegLE (hb.structConst (y * w₀)⁻¹ (y * w₀) w₀) (nL cs L : ℤ) :=
    (hb.isBound_iff_degLE _).mp D.isBound_nL _ _ _
  rw [hsum] at hdeg ⊢
  rw [← hN] at hdeg ⊢
  exact (hww.top.add_of_degLE hrest hdeg).1.ne'

/-- **The left cell of `w₀`** (Xi, Corollary 1.6): `u ∼_L w₀` iff `u = x w₀` with `x` minimal in
`x W_J`. -/
theorem lowest_left_cell (hw₀ : IsLongest cs J w₀) (hN : L w₀ = nL cs L) (u : W) :
    D.eqvL u w₀ ↔ ∃ x : W, (∀ i ∈ J, ¬cs.IsRightDescent x i) ∧ u = x * w₀ := by
  constructor
  · intro hu
    have hd : ∀ i ∈ J, cs.IsRightDescent u i := fun i hi =>
      D.isRightDescent_of_leL hu.1 (hw₀.isRightDescent hi)
    refine ⟨u * w₀, fun i hi => not_isRightDescent_mul_longest cs hd hw₀ hi, ?_⟩
    rw [mul_assoc, hw₀.mul_self, mul_one]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨D.leL_mul _ x w₀ rfl (length_mul_of_forall_not_isRightDescent cs hx hw₀.1), ?_⟩
    have h := D.top_coeff_inv_mul_ne_zero hw₀ hN hx
    have hne : D.h (x * w₀)⁻¹ (x * w₀) w₀ ≠ 0 := fun h0 => h (by
      rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])
    exact (D.le_of_h_ne_zero hne).2

/-- Lengths for `w = w' k` with `w'` minimal in `w' W_J` and `k ∈ W_J`: `w' w₀ = w (k⁻¹ w₀)` with
the lengths adding. -/
theorem length_mul_inv_longest (hw₀ : IsLongest cs J w₀) {w' k : W}
    (hw' : ∀ i ∈ J, ¬cs.IsRightDescent w' i) (hk : k ∈ parabolic cs J) :
    cs.length (w' * k * (k⁻¹ * w₀)) = cs.length (w' * k) + cs.length (k⁻¹ * w₀) := by
  have e : w' * k * (k⁻¹ * w₀) = w' * w₀ := by group
  have l1 := length_mul_of_forall_not_isRightDescent cs hw' hw₀.1
  have l2 := length_mul_of_forall_not_isRightDescent cs hw' hk
  have l3 := hw₀.length_mul' ((parabolic cs J).inv_mem hk)
  rw [cs.length_inv] at l3
  rw [e, l1, l2]
  omega

/-- **The lowest two-sided cell** (Xi, Theorem 1.5): `w₀ ≤_LR w` for every `w`, and every `z`
with `a(z) = N_L(W)` satisfies `z ∼_LR w₀`. -/
theorem lowest_two_sided_cell (hw₀ : IsLongest cs J w₀) (hN : L w₀ = nL cs L) :
    (∀ w : W, D.leLR w₀ w) ∧ ∀ z : W, D.a z = nL cs L → D.eqvLR z w₀ := by
  classical
  have hcell : ∀ {w' : W}, (∀ i ∈ J, ¬cs.IsRightDescent w' i) → D.eqvL (w' * w₀) w₀ :=
    fun hw' => (D.lowest_left_cell hw₀ hN _).mpr ⟨_, hw', rfl⟩
  refine ⟨fun w => ?_, fun z hz => ?_⟩
  · obtain ⟨w', k, rfl, hk, hw'⟩ := exists_mul_right_min (cs := cs) J w
    have hR := D.leR_mul (length_mul_inv_longest hw₀ hw' hk)
    have e : w' * k * (k⁻¹ * w₀) = w' * w₀ := by group
    rw [e] at hR
    exact D.leLR_trans (D.leLR_of_leL (hcell hw').2) (D.leLR_of_leR hR)
  · -- `Γ(x,y,z) ≠ 0` for some `x, y`
    obtain ⟨x, y, hxy⟩ := D.a_attained z
    rw [hz] at hxy
    have hxz := (D.top_coeff_ne_zero hxy).2.2.2.1
    obtain ⟨y', k, rfl, hk, hy'⟩ := exists_mul_right_min (cs := cs) J y
    have hlen := length_mul_inv_longest hw₀ hy' hk
    have e : y' * k * (k⁻¹ * w₀) = y' * w₀ := by group
    -- some `f_{z,u,z'}` is non-zero, `u = k⁻¹ w₀`
    obtain ⟨z', hz'⟩ := hb.exists_structConst_ne_zero z (k⁻¹ * w₀)
    obtain ⟨d, hd0, hdtop⟩ :=
      (hb.structConst_eq_zero_or_top _ z (k⁻¹ * w₀) rfl z').resolve_left hz'
    -- `Γ(x, yu, z') ≠ 0`
    have htopxy : Top (hb.structConst x (y' * k) z) (nL cs L : ℤ) := by
      rw [(D.top_coeff_eq x (y' * k) z).1] at hxy
      rcases hb.posLead_structConst x (y' * k) z with h0 | ⟨m, hm⟩
      · rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hxy
        exact absurd rfl hxy
      · have hmN : m ≤ nL cs L := hm.le_of_degLE ((hb.isBound_iff_degLE _).mp D.isBound_nL _ _ _)
        rcases eq_or_lt_of_le hmN with rfl | hlt
        · exact hm
        · exact absurd (hm.2 _ hlt) hxy
    have hsupp : z ∈ (hb.basis.repr (hb.basis x * hb.basis (y' * k))).support := by
      rw [Finsupp.mem_support_iff]
      exact htopxy.ne_zero
    have hdeg : DegLE (hb.structConst x (y' * k * (k⁻¹ * w₀)) z') (nL cs L : ℤ) :=
      (hb.isBound_iff_degLE _).mp D.isBound_nL _ _ _
    rw [hb.structConst_mul_right hlen] at hdeg
    have hpos : ∀ d' ∈ (hb.basis.repr (hb.basis x * hb.basis (y' * k))).support,
        PosLead (hb.structConst x (y' * k) d' * hb.structConst d' (k⁻¹ * w₀) z') :=
      fun d' _ => (hb.posLead_structConst _ _ _).mul (hb.posLead_structConst _ _ _)
    have hterm := htopxy.mul hdtop
    have hd : d = 0 := by
      have := hterm.le_of_degLE (PosLead.degLE_of_sum hpos hdeg hsupp)
      omega
    rw [hd, add_zero] at hterm
    have hne := HeckeBasis.coeff_sum_ne_zero_of_top hpos hdeg hsupp hterm
    rw [← hb.structConst_mul_right hlen, ← (D.top_coeff_eq _ _ _).1] at hne
    have hxl := (D.top_coeff_ne_zero hne).2.2.2.2.2
    rw [e] at hxl
    -- `(y' w₀)⁻¹ ∼_R w₀`
    have hR := D.eqvR_inv_of_eqvL (hcell hy')
    rw [hw₀.inv_eq] at hR
    refine ⟨?_, ?_⟩
    · exact D.leLR_trans (D.leLR_of_leR hxz.2)
        (D.leLR_trans (D.leLR_of_leL hxl.1) (D.leLR_of_leR hR.1))
    · exact D.leLR_trans (D.leLR_of_leR hR.2)
        (D.leLR_trans (D.leLR_of_leL hxl.2) (D.leLR_of_leR hxz.1))

end KLData

end LusztigBound
