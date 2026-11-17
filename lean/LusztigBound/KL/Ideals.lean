/-
Left multiplication by `T_s` on the Kazhdan–Lusztig basis, the left ideals of Lemma 8.2, and the
first values of the **a**-function (G. Lusztig, *Hecke algebras with unequal parameters*, 5.5,
Theorem 6.6(b), Lemmas 8.2 and 8.4, 13.1(d), Proposition 13.7).

* `kl_simple`: `c_s = T_s + v^{-L(s)}`.
* `simple_mul_kl_of_isLeftDescent`: if `sw < w`, then `T_s c_w = v^{L(s)} c_w`.
* `klBasis_repr_eq_zero_of_simple_mul_eq`: if `T_s X = v^{L(s)} X`, then `X` is a combination of
  the `c_z` with `sz < z`.
* `KLData.mul_mem_idealL`: the `c_z` with `z ≤_L y` span a left ideal (Lemma 8.2);
  `KLData.le_of_h_ne_zero`: if `h_{x,y,z} ≠ 0`, then `z ≤_R x` and `z ≤_L y`.
* `KLData.a_one`: `a(1) = 0`; `KLData.a_pos`: `a(z) ≥ L(s)` for some `s`, if `z ≠ 1`.

The proof of `T_s c_w = v^{L(s)} c_w` does not use the elements `μ^s_{z,w}` of Lusztig, §6: the
difference `δ = T_s c_w - v^{L(s)} c_w` is fixed by the bar involution, its coefficient at `T_y`
lies in `𝒜_{<0}` when `sy < y`, and for `sy > y` it is `-v^{L(s)}` times the coefficient at
`T_{sy}`; so a term of greatest length cannot exist.
-/
import LusztigBound.KL.Inverse

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-- `vT n` is `v^n ∈ 𝒜 = ℤ[v, v⁻¹]`. -/
local notation "vT" => (LaurentPolynomial.T : ℤ → ℤ[T;T⁻¹])

/-! ### Laurent polynomials -/

theorem isNegative_T {n : ℤ} (hn : n < 0) : IsNegative (LaurentPolynomial.T n : ℤ[T;T⁻¹]) :=
  isNegative_iff_degLE.mpr ((degLE_T n).mono (by omega))

/-- `𝒜_{≤0} 𝒜_{<0} ⊆ 𝒜_{<0}`. -/
theorem IsNegative.degLE_mul {p q : ℤ[T;T⁻¹]} (hp : DegLE p 0) (hq : IsNegative q) :
    IsNegative (p * q) := by
  rw [mul_comm]
  exact hq.mul_degLE hp

theorem IsNegative.sum {ι : Type*} {s : Finset ι} {f : ι → ℤ[T;T⁻¹]}
    (h : ∀ i ∈ s, IsNegative (f i)) : IsNegative (∑ i ∈ s, f i) :=
  isNegative_iff_degLE.mpr (DegLE.sum fun i hi => isNegative_iff_degLE.mp (h i hi))

theorem T_mul_T_neg (n : ℤ) :
    (LaurentPolynomial.T n * vT (-n) : ℤ[T;T⁻¹]) = 1 := by
  rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-- `p_{y,w} ∈ 𝒜_{<0}` for `y ≠ w`. -/
theorem isNegative_repr_kl {w y : W} (h : y ≠ w) :
    IsNegative (hb.basis.repr (hb.kl w) y) := by
  classical
  have h1 := hb.isNegative_repr_kl_sub w y
  rwa [map_sub, Finsupp.sub_apply, hb.basis.repr_self, Finsupp.single_apply,
    ite_eq_right (Ne.symm h), sub_zero] at h1

/-! ### `c_s` -/

/-- **Lusztig 5.5.** `c_s = T_s + v^{-L(s)}`. -/
theorem kl_simple (i : B) : hb.kl (cs.simple i) =
    hb.basis (cs.simple i) + vT (-(L (cs.simple i) : ℤ)) • (1 : H) := by
  have hpos : (0 : ℤ) < (L (cs.simple i) : ℤ) := by exact_mod_cast L.simple_pos i
  have hbar : hb.bar (hb.basis (cs.simple i) +
      vT (-(L (cs.simple i) : ℤ)) • (1 : H)) =
      hb.basis (cs.simple i) + vT (-(L (cs.simple i) : ℤ)) • (1 : H) := by
    have e : hb.bar (hb.basis (cs.simple i)) = hb.basis (cs.simple i) - L.xi i • (1 : H) :=
      hb.barₗ_simple i
    rw [map_add, hb.bar_smul, map_one, barRing_T, neg_neg, e]
    unfold WeightFunction.xi
    rw [sub_smul]
    abel
  have hδ := hb.eq_zero_of_bar_eq_of_isNegative
    (δ := hb.basis (cs.simple i) + vT (-(L (cs.simple i) : ℤ)) • (1 : H) -
      hb.kl (cs.simple i))
    (by rw [map_sub, hbar, hb.bar_kl]) (fun z => by
      have e : hb.basis (cs.simple i) + vT (-(L (cs.simple i) : ℤ)) • (1 : H) -
          hb.kl (cs.simple i) = vT (-(L (cs.simple i) : ℤ)) • (1 : H) -
            (hb.kl (cs.simple i) - hb.basis (cs.simple i)) := by abel
      rw [e, map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
      refine IsNegative.sub ((isNegative_T (by omega)).mul_degLE ?_)
        (hb.isNegative_repr_kl_sub _ z)
      rw [← hb.basis_one]
      exact degCoeff_basis (hb := hb) 1 z)
  exact (sub_eq_zero.mp hδ).symm

/-! ### `T_s c_w` for `sw < w` -/

/-- **Lusztig, Theorem 6.6(b).** If `sw < w`, then `T_s c_w = v^{L(s)} c_w`. -/
theorem simple_mul_kl_of_isLeftDescent {w : W} {i : B} (hd : cs.IsLeftDescent w i) :
    hb.basis (cs.simple i) * hb.kl w = vT (L (cs.simple i) : ℤ) • hb.kl w := by
  classical
  have hpos : (0 : ℤ) < (L (cs.simple i) : ℤ) := by exact_mod_cast L.simple_pos i
  have hTT := T_mul_T_neg (L (cs.simple i) : ℤ)
  have hxi : L.xi i = vT (L (cs.simple i) : ℤ) -
      vT (-(L (cs.simple i) : ℤ)) := rfl
  obtain ⟨δ, hδdef⟩ : ∃ δ : H, δ = hb.basis (cs.simple i) * hb.kl w -
      vT (L (cs.simple i) : ℤ) • hb.kl w := ⟨_, rfl⟩
  -- `δ` is fixed by the bar involution
  have hbar : hb.bar δ = δ := by
    have e : hb.bar (hb.basis (cs.simple i)) = hb.basis (cs.simple i) - L.xi i • (1 : H) :=
      hb.barₗ_simple i
    rw [hδdef, map_sub, map_mul, hb.bar_smul, hb.bar_kl, e, barRing_T, hxi, sub_mul,
      smul_mul_assoc, one_mul, sub_smul]
    abel
  -- the coefficients of `δ`
  have hrepr : ∀ y, hb.basis.repr δ y = hb.basis.repr (hb.kl w) (cs.simple i * y) +
      (if cs.IsLeftDescent y i then L.xi i * hb.basis.repr (hb.kl w) y else 0) -
      vT (L (cs.simple i) : ℤ) * hb.basis.repr (hb.kl w) y := by
    intro y
    rw [hδdef, map_sub, Finsupp.sub_apply, hb.repr_simple_mul, map_smul, Finsupp.smul_apply,
      smul_eq_mul]
  have hdesc : ∀ y, cs.IsLeftDescent y i → hb.basis.repr δ y =
      hb.basis.repr (hb.kl w) (cs.simple i * y) -
        vT (-(L (cs.simple i) : ℤ)) * hb.basis.repr (hb.kl w) y := by
    intro y hy
    rw [hrepr, ite_eq_left hy, hxi]
    ring
  have hasc : ∀ y, ¬cs.IsLeftDescent y i → hb.basis.repr δ y =
      -(vT (L (cs.simple i) : ℤ) * hb.basis.repr δ (cs.simple i * y)) := by
    intro y hy
    have hy' : cs.IsLeftDescent (cs.simple i * y) i := by
      rw [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
      exact hy
    rw [hdesc _ hy', hrepr, ite_eq_right hy, cs.simple_mul_simple_cancel_left]
    linear_combination (-(hb.basis.repr (hb.kl w) (cs.simple i * y))) * hTT
  have hneg : ∀ y, cs.IsLeftDescent y i → IsNegative (hb.basis.repr δ y) := by
    intro y hy
    rw [hdesc y hy]
    have hne : cs.simple i * y ≠ w := by
      intro h
      rw [← h] at hd
      exact (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hy) hd
    exact (hb.isNegative_repr_kl hne).sub
      ((isNegative_T (by omega)).mul_degLE (hb.degCoeff_kl w y))
  -- a term of greatest length cannot exist
  have hzero : δ = 0 := by
    by_contra hne
    obtain ⟨z, hz, hlow⟩ := hb.exists_max_length hne
    have htop := hb.repr_map_of_mem_low hb.barₗ hb.barₗ_basis_sub_mem_low hlow (z := z) rfl
    have h2 : hb.barₗ δ = δ := hbar
    rw [h2] at htop
    by_cases hzd : cs.IsLeftDescent z i
    · exact hz (eq_zero_of_isNegative_of_barRing_eq (hneg z hzd) htop.symm)
    · have h0 : hb.basis.repr δ (cs.simple i * z) = 0 := by
        refine hb.repr_eq_zero_of_mem_low hlow ?_
        have := cs.not_isLeftDescent_iff.mp hzd
        omega
      exact hz (by rw [hasc z hzd, h0, mul_zero, neg_zero])
  rw [hδdef] at hzero
  exact sub_eq_zero.mp hzero

/-- If `sy < y` for every `c_y` occurring in `X = ∑ β_y c_y`, then `T_s X = v^{L(s)} X`. -/
theorem simple_mul_linearCombination_kl {β : W →₀ ℤ[T;T⁻¹]} {i : B}
    (hβ : ∀ y, β y ≠ 0 → cs.IsLeftDescent y i) :
    hb.basis (cs.simple i) * Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl β =
      vT (L (cs.simple i) : ℤ) • Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl β := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [mul_smul_comm, hb.simple_mul_kl_of_isLeftDescent (hβ y (Finsupp.mem_support_iff.mp hy)),
    smul_comm]

/-! ### The elements `X` with `T_s X = v^{L(s)} X` -/

/-- If `T_s Y = v^{L(s)} Y` and `sy > y`, then the coefficient of `T_y` in `Y` is `v^{-L(s)}`
times the coefficient of `T_{sy}`. -/
theorem repr_eq_of_simple_mul_eq {Y : H} {i : B}
    (hY : hb.basis (cs.simple i) * Y = vT (L (cs.simple i) : ℤ) • Y) {y : W}
    (hy : ¬cs.IsLeftDescent y i) :
    hb.basis.repr Y y =
      vT (-(L (cs.simple i) : ℤ)) * hb.basis.repr Y (cs.simple i * y) := by
  classical
  have hy' : cs.IsLeftDescent (cs.simple i * y) i := by
    rw [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
    exact hy
  have h : hb.basis.repr (hb.basis (cs.simple i) * Y) (cs.simple i * y) =
      hb.basis.repr (vT (L (cs.simple i) : ℤ) • Y) (cs.simple i * y) := by
    rw [hY]
  have hxi : L.xi i = vT (L (cs.simple i) : ℤ) -
      vT (-(L (cs.simple i) : ℤ)) := rfl
  rw [hb.repr_simple_mul, ite_eq_left hy', cs.simple_mul_simple_cancel_left, map_smul,
    Finsupp.smul_apply, smul_eq_mul, hxi] at h
  linear_combination h

/-- If the `T_y` occurring in `g` satisfy `sy > y` and `T_s (∑ g_y c_y) = v^{L(s)} ∑ g_y c_y`,
then `g = 0`. -/
theorem eq_zero_of_simple_mul_klMap_eq {g : H} {i : B}
    (hsupp : ∀ y, hb.basis.repr g y ≠ 0 → ¬cs.IsLeftDescent y i)
    (hg : hb.basis (cs.simple i) * hb.klMap g =
      vT (L (cs.simple i) : ℤ) • hb.klMap g) : g = 0 := by
  by_contra hne
  obtain ⟨z₀, hz₀, hlow⟩ := hb.exists_max_length hne
  have hz₀d : ¬cs.IsLeftDescent z₀ i := hsupp z₀ hz₀
  have htop := hb.repr_map_of_mem_low hb.klMap hb.klMap_basis_sub_mem_low hlow (z := z₀) rfl
  rw [RingHom.id_apply] at htop
  have hlow' : hb.klMap g ∈ hb.low (cs.length z₀ + 1) :=
    hb.map_mem_low hb.klMap hb.klMap_basis_sub_mem_low hlow
  have h0 : hb.basis.repr (hb.klMap g) (cs.simple i * z₀) = 0 := by
    refine hb.repr_eq_zero_of_mem_low hlow' ?_
    have := cs.not_isLeftDescent_iff.mp hz₀d
    omega
  have h1 := hb.repr_eq_of_simple_mul_eq hg hz₀d
  rw [h0, mul_zero] at h1
  exact hz₀ (by rw [← htop, h1])

/-- **Lusztig, Lemma 8.4** (one inclusion). If `T_s X = v^{L(s)} X`, then `X` is a combination
of the `c_z` with `sz < z`: the coordinate of `X` at `c_z` vanishes when `sz > z`. -/
theorem klBasis_repr_eq_zero_of_simple_mul_eq {X : H} {i : B}
    (hX : hb.basis (cs.simple i) * X = vT (L (cs.simple i) : ℤ) • X) {z : W}
    (hz : ¬cs.IsLeftDescent z i) : hb.klBasis.repr X z = 0 := by
  classical
  obtain ⟨α, hα⟩ : ∃ α : W →₀ ℤ[T;T⁻¹], α = hb.klBasis.repr X := ⟨_, rfl⟩
  have hXα : X = Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl α := by
    rw [hα, hb.linearCombination_kl_repr]
  have hsplit : Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl α =
      Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl (α.filter fun y => cs.IsLeftDescent y i) +
        Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl (α.filter fun y => ¬cs.IsLeftDescent y i) := by
    rw [← map_add, Finsupp.filter_add_filter_not]
  have h₂ := hb.simple_mul_linearCombination_kl
    (β := α.filter fun y => cs.IsLeftDescent y i) (i := i) (fun y hy => by
      by_contra hnd
      exact hy (by rw [Finsupp.filter_apply, ite_eq_right hnd]))
  have hg : hb.basis.repr (Finsupp.linearCombination ℤ[T;T⁻¹] hb.basis
      (α.filter fun y => ¬cs.IsLeftDescent y i)) = α.filter fun y => ¬cs.IsLeftDescent y i :=
    hb.basis.repr_linearCombination _
  have e : hb.klMap (Finsupp.linearCombination ℤ[T;T⁻¹] hb.basis
      (α.filter fun y => ¬cs.IsLeftDescent y i)) =
      X - Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl (α.filter fun y => cs.IsLeftDescent y i) := by
    rw [hb.klMap_eq, hg, hXα, hsplit, add_sub_cancel_left]
  have h₁ : hb.basis (cs.simple i) * hb.klMap (Finsupp.linearCombination ℤ[T;T⁻¹] hb.basis
      (α.filter fun y => ¬cs.IsLeftDescent y i)) =
      vT (L (cs.simple i) : ℤ) • hb.klMap
        (Finsupp.linearCombination ℤ[T;T⁻¹] hb.basis
          (α.filter fun y => ¬cs.IsLeftDescent y i)) := by
    rw [e, mul_sub, smul_sub, hX, h₂]
  have hg0 := hb.eq_zero_of_simple_mul_klMap_eq (fun y hy => by
    rw [hg, Finsupp.filter_apply] at hy
    by_contra hd
    exact hy (ite_eq_right (not_not.mpr hd))) h₁
  have hα₁ : (α.filter fun y => ¬cs.IsLeftDescent y i) = 0 := by
    rw [← hg, hg0, map_zero]
  have hz' : α z = (α.filter fun y => ¬cs.IsLeftDescent y i) z := by
    rw [Finsupp.filter_apply, ite_eq_left hz]
  rw [← hα, hz', hα₁, Finsupp.zero_apply]

/-! ### The coefficient of `c_1` in `c_x c_y`, and `c_s c_z` for `sz < z` -/

theorem klStructConst_eq_zero_of_ne_one_left {x : W} (hx : x ≠ 1) (y : W) :
    hb.klStructConst x y 1 = 0 := by
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hx
  unfold klStructConst
  refine hb.klBasis_repr_eq_zero_of_simple_mul_eq (i := i) ?_ (cs.not_isLeftDescent_one i)
  rw [← mul_assoc, hb.simple_mul_kl_of_isLeftDescent hi, smul_mul_assoc]

/-- `h_{x,y,1} = 0` unless `x = y = 1`. -/
theorem klStructConst_eq_zero_of_ne_one {x y : W} (h : x ≠ 1 ∨ y ≠ 1) :
    hb.klStructConst x y 1 = 0 := by
  rcases h with h | h
  · exact hb.klStructConst_eq_zero_of_ne_one_left h y
  · rw [hb.klStructConst_inv, inv_one]
    exact hb.klStructConst_eq_zero_of_ne_one_left (inv_ne_one.mpr h) _

/-- **Lusztig, Theorem 6.6(b).** If `sz < z`, then `c_s c_z = (v^{L(s)} + v^{-L(s)}) c_z`, so
`h_{s,z,z} = v^{L(s)} + v^{-L(s)}`. -/
theorem klStructConst_simple_self {z : W} {i : B} (hd : cs.IsLeftDescent z i) :
    hb.klStructConst (cs.simple i) z z = vT (L (cs.simple i) : ℤ) +
      vT (-(L (cs.simple i) : ℤ)) := by
  have h : hb.kl (cs.simple i) * hb.kl z = Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl
      (Finsupp.single z (vT (L (cs.simple i) : ℤ) +
        vT (-(L (cs.simple i) : ℤ)))) := by
    rw [Finsupp.linearCombination_single, hb.kl_simple, add_mul, smul_mul_assoc, one_mul,
      hb.simple_mul_kl_of_isLeftDescent hd, add_smul]
  have h' := hb.eq_klStructConst h z
  rw [Finsupp.single_eq_same] at h'
  exact h'.symm

end HeckeBasis

namespace KLData

variable {hb : HeckeBasis cs L H} (D : KLData hb)

/-! ### The left ideals of Lemma 8.2 -/

/-- The span of the `c_z` with `z ≤_L y` (Lusztig, Lemma 8.2). -/
noncomputable def idealL (y : W) : Submodule ℤ[T;T⁻¹] H :=
  Submodule.span ℤ[T;T⁻¹] (D.c '' {z | D.leL z y})

theorem c_mem_idealL {z y : W} (h : D.leL z y) : D.c z ∈ D.idealL y :=
  Submodule.subset_span ⟨z, h, rfl⟩

theorem c_simple_mul_c_mem_idealL (i : B) {z y : W} (h : D.leL z y) :
    D.c (cs.simple i) * D.c z ∈ D.idealL y := by
  rw [D.mul_eq, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun z' hz' => Submodule.smul_mem _ _ (D.c_mem_idealL ?_)
  exact Relation.ReflTransGen.head ⟨i, Finsupp.mem_support_iff.mp hz'⟩ h

theorem basis_simple_mul_mem_idealL (i : B) {y : W} {X : H} (hX : X ∈ D.idealL y) :
    hb.basis (cs.simple i) * X ∈ D.idealL y := by
  unfold KLData.idealL at hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    have e : hb.basis (cs.simple i) * D.c z = D.c (cs.simple i) * D.c z -
        vT (-(L (cs.simple i) : ℤ)) • D.c z := by
      rw [D.c_eq, hb.kl_simple, add_mul, smul_mul_assoc, one_mul, add_sub_cancel_right]
    rw [e]
    exact Submodule.sub_mem _ (D.c_simple_mul_c_mem_idealL i hz)
      (Submodule.smul_mem _ _ (D.c_mem_idealL hz))
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb' =>
    rw [mul_add]
    exact Submodule.add_mem _ ha hb'
  | smul a x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

theorem basis_mul_mem_idealL {y : W} {X : H} (hX : X ∈ D.idealL y) : ∀ (n : ℕ) (x : W),
    cs.length x = n → hb.basis x * X ∈ D.idealL y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx
  by_cases h1 : x = 1
  · subst h1
    rw [hb.basis_one, one_mul]
    exact hX
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
  have hlt : cs.length (cs.simple i * x) < n := by
    have := cs.isLeftDescent_iff.mp hi
    omega
  rw [hb.basis_eq_simple_mul hi, mul_assoc]
  exact D.basis_simple_mul_mem_idealL i (ih _ hlt _ rfl)

/-- **Lusztig, Lemma 8.2.** The `c_z` with `z ≤_L y` span a left ideal of `H`. -/
theorem mul_mem_idealL (Y : H) {y : W} {X : H} (hX : X ∈ D.idealL y) :
    Y * X ∈ D.idealL y := by
  refine hb.basis_induction (p := fun Y => Y * X ∈ D.idealL y)
    (fun x => D.basis_mul_mem_idealL hX _ x rfl) ?_ ?_ ?_ Y
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro a b ha hb'
    rw [add_mul]
    exact Submodule.add_mem _ ha hb'
  · intro a x hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx

/-- If `h_{x,y,z} ≠ 0`, then `z ≤_L y`. -/
theorem leL_of_h_ne_zero {x y z : W} (h : D.h x y z ≠ 0) : D.leL z y := by
  classical
  have hmem : D.c x * D.c y ∈ D.idealL y :=
    D.mul_mem_idealL _ (D.c_mem_idealL Relation.ReflTransGen.refl)
  have hc : (D.c : W → H) = hb.klBasis := by
    rw [D.c_eq]
    exact funext fun w => (hb.klBasis_apply w).symm
  unfold KLData.idealL at hmem
  rw [hc] at hmem
  have hsub := hb.klBasis.repr_support_subset_of_mem_span _ hmem
  rw [D.h_apply] at h
  have hz : z ∈ (hb.klBasis.repr (hb.klBasis x * hb.klBasis y)).support := by
    rw [Finsupp.mem_support_iff, hb.klBasis_apply, hb.klBasis_apply]
    exact h
  exact hsub hz

/-- **Lusztig 13.1(d).** If `h_{x,y,z} ≠ 0`, then `z ≤_R x` and `z ≤_L y`. -/
theorem le_of_h_ne_zero {x y z : W} (h : D.h x y z ≠ 0) : D.leR z x ∧ D.leL z y := by
  refine ⟨?_, D.leL_of_h_ne_zero h⟩
  rw [D.h_inv] at h
  exact (D.leR_inv z x).mpr (D.leL_of_h_ne_zero h)

/-! ### Proposition 13.7 -/

/-- **Lusztig, Proposition 13.7(a).** `a(1) = 0`. -/
theorem a_one : D.a 1 = 0 := by
  obtain ⟨x, y, hxy⟩ := D.a_attained 1
  rw [D.h_apply] at hxy
  by_cases h : x ≠ 1 ∨ y ≠ 1
  · rw [hb.klStructConst_eq_zero_of_ne_one h] at hxy
    simp at hxy
  · push Not at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hb.klStructConst_one] at hxy
    have h0 := (coeff_one_ne_zero_iff _).mp hxy
    exact_mod_cast h0

/-- **Lusztig, Proposition 13.7(b).** If `z ≠ 1`, then `a(z) ≥ L(s)` for some `s ∈ S`. -/
theorem a_pos {z : W} (hz : z ≠ 1) : ∃ i : B, L (cs.simple i) ≤ D.a z := by
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hz
  refine ⟨i, ?_⟩
  have hpos : (0 : ℤ) < (L (cs.simple i) : ℤ) := by exact_mod_cast L.simple_pos i
  have h := D.a_bound (cs.simple i) z z (L (cs.simple i) : ℤ) (by
    rw [D.h_apply, hb.klStructConst_simple_self hi, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply, ite_eq_left rfl,
      ite_eq_right (by omega), add_zero]
    exact one_ne_zero)
  exact_mod_cast h

end KLData

end LusztigBound
