/-
The leading term of `p_{1,z}` (G. Lusztig, *Hecke algebras with unequal parameters*,
Proposition 5.4(a) and 14.1).

Main results, for the Kazhdan–Lusztig elements `c_w = ∑_y p_{y,w} T_y`:

* `HeckeBasis.weight_lt_of_repr_kl_ne_zero`: if `p_{y,w} ≠ 0` and `y ≠ w`, then `L(y) < L(w)`;
* `HeckeBasis.valGE_repr_kl`: `p_{y,w} ∈ v^{L(y)-L(w)} ℤ[v]`;
* `HeckeBasis.coeff_repr_kl_one`: the coefficient of `v^{-L(w)}` in `p_{1,w}` is `1`;
* `KLData.hasLeadingTerms`: every `p_{1,z}` is non-zero, so `Δ(z)` and `n_z` are defined;
* `KLData.IsLeading.pos_and_le`: `0 < Δ(z) ≤ L(z)` for `z ≠ 1`.

The proof does not use the Bruhat order or the polynomials `r_{x,y}` of Lusztig, §4. Instead:

1. The bar involution is triangular for the filtration of `H` by the weight `L`
   (`bar_basis_sub_mem_lowOf_weight`): `T̄_w - T_w` is a combination of the `T_y` with
   `L(y) < L(w)`. With the uniqueness argument of Theorem 5.2 this gives the first statement.
2. `T̄_z` has its coefficient at `T_y` in `v^{L(y)-L(z)} ℤ[v]` (`valCoeff_bar_basis`). Writing
   `c_w = c̄_w = ∑_z p̄_{z,w} T̄_z` gives the second statement.
3. Let `ind : H → 𝒜` be the homomorphism `T_w ↦ v^{L(w)}`. It commutes with the bar involutions,
   so `ind(c_w) = ∑_y p_{y,w} v^{L(y)}` is invariant under `v ↦ v⁻¹`. Its coefficient at
   `v^{L(w)}` is `1` (only `y = w` contributes, by 1.), hence so is its coefficient at
   `v^{-L(w)}`; by 2. only `y = 1` contributes there.
-/
import LusztigBound.KL.Ideals

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-- `vT n` is `v^n ∈ 𝒜 = ℤ[v, v⁻¹]`. -/
local notation "vT" => (LaurentPolynomial.T : ℤ → ℤ[T;T⁻¹])

/-! ### Weights -/

theorem WeightFunction.map_simple_mul_of_not_isLeftDescent (L : WeightFunction cs) {y : W}
    {i : B} (h : ¬cs.IsLeftDescent y i) : L (cs.simple i * y) = L (cs.simple i) + L y :=
  L.map_mul_of_length_add _ _ (by rw [cs.length_simple, cs.not_isLeftDescent_iff.mp h]; ring)

theorem WeightFunction.map_eq_of_isLeftDescent (L : WeightFunction cs) {y : W} {i : B}
    (h : cs.IsLeftDescent y i) : L y = L (cs.simple i) + L (cs.simple i * y) := by
  have h1 := L.map_simple_mul_of_not_isLeftDescent (y := cs.simple i * y) (i := i)
    (HeckeBasis.not_isLeftDescent_simple_mul h)
  rwa [cs.simple_mul_simple_cancel_left] at h1

theorem WeightFunction.map_simple_mul_le (L : WeightFunction cs) (i : B) (y : W) :
    L (cs.simple i * y) ≤ L (cs.simple i) + L y := by
  by_cases h : cs.IsLeftDescent y i
  · have := L.map_eq_of_isLeftDescent h
    omega
  · exact (L.map_simple_mul_of_not_isLeftDescent h).le

/-- `L(y) > 0` for `y ≠ 1`. -/
theorem WeightFunction.pos_of_ne_one (L : WeightFunction cs) {y : W} (h : y ≠ 1) : 0 < L y := by
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h
  have h1 := L.map_eq_of_isLeftDescent hi
  have h2 := L.simple_pos i
  omega

/-! ### Valuations of Laurent polynomials -/

/-- All exponents of `v` occurring in `p` are `≥ n`: `p ∈ v^n ℤ[v]`. -/
def ValGE (p : ℤ[T;T⁻¹]) (n : ℤ) : Prop :=
  ∀ k, k < n → p.coeff k = 0

theorem valGE_iff_degLE_barRing {p : ℤ[T;T⁻¹]} {n : ℤ} :
    ValGE p n ↔ DegLE (barRing p) (-n) := by
  constructor
  · intro h k hk
    rw [coeff_barRing]
    exact h (-k) (by omega)
  · intro h k hk
    have h1 := h (-k) (by omega)
    rwa [coeff_barRing, neg_neg] at h1

theorem ValGE.mono {p : ℤ[T;T⁻¹]} {m n : ℤ} (h : ValGE p m) (hnm : n ≤ m) : ValGE p n :=
  fun k hk => h k (by omega)

theorem valGE_zero (n : ℤ) : ValGE 0 n := fun _ _ => rfl

theorem ValGE.add {p q : ℤ[T;T⁻¹]} {n : ℤ} (hp : ValGE p n) (hq : ValGE q n) :
    ValGE (p + q) n := fun k hk => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp k hk, hq k hk, add_zero]

theorem ValGE.sub {p q : ℤ[T;T⁻¹]} {n : ℤ} (hp : ValGE p n) (hq : ValGE q n) :
    ValGE (p - q) n := fun k hk => by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hp k hk, hq k hk, sub_zero]

theorem ValGE.sum {ι : Type*} {s : Finset ι} {f : ι → ℤ[T;T⁻¹]} {n : ℤ}
    (h : ∀ i ∈ s, ValGE (f i) n) : ValGE (∑ i ∈ s, f i) n := fun k hk => by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi k hk

theorem ValGE.mul {p q : ℤ[T;T⁻¹]} {d e : ℤ} (hp : ValGE p d) (hq : ValGE q e) :
    ValGE (p * q) (d + e) := by
  rw [valGE_iff_degLE_barRing] at hp hq ⊢
  rw [map_mul, neg_add]
  exact hp.mul hq

theorem valGE_T (n : ℤ) : ValGE (vT n) n := fun k hk => by
  rw [LaurentPolynomial.T_apply, ite_eq_right (by omega)]

theorem valGE_one : ValGE (1 : ℤ[T;T⁻¹]) 0 := by
  rw [← LaurentPolynomial.T_zero]
  exact valGE_T 0

/-- If `p ∈ v^n ℤ[v⁻¹]`, then `p̄ ∈ v^{-n} ℤ[v]`. -/
theorem valGE_barRing_of_degLE {p : ℤ[T;T⁻¹]} {n : ℤ} (h : DegLE p n) :
    ValGE (barRing p) (-n) := by
  rw [valGE_iff_degLE_barRing, barRing_barRing, neg_neg]
  exact h

theorem WeightFunction.valGE_xi (L : WeightFunction cs) (i : B) :
    ValGE (L.xi i) (-(L (cs.simple i) : ℤ)) := by
  unfold WeightFunction.xi
  exact ((valGE_T _).mono (by omega)).sub (valGE_T _)

/-- A non-zero Laurent polynomial without positive exponents has a leading term `n v^{-d}`. -/
theorem exists_leading_term {p : ℤ[T;T⁻¹]} (hp : p ≠ 0) (hdeg : DegLE p 0) :
    ∃ (d : ℕ) (n : ℤ), n ≠ 0 ∧ p.coeff (-(d : ℤ)) = n ∧
      ∀ m : ℤ, -(d : ℤ) < m → p.coeff m = 0 := by
  have hsupp : p.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    exact hp (AddMonoidAlgebra.coeff_injective (by rw [h0, AddMonoidAlgebra.coeff_zero]))
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun k : ℤ => k) hsupp
  have hm' : p.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
  have hm0 : m ≤ 0 := by
    by_contra h
    exact hm' (hdeg m (by omega))
  have hd : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
  refine ⟨(-m).toNat, p.coeff m, hm', ?_, ?_⟩
  · rw [hd, neg_neg]
  · intro k hk
    by_contra hne
    have h1 := hmax k (Finsupp.mem_support_iff.mpr hne)
    rw [hd, neg_neg] at hk
    have h2 : k ≤ m := h1
    omega

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-! ### Filtrations of `H` by a function `φ : W → ℕ`

For `φ = ℓ` these are the submodules `HeckeBasis.low n` of `KL/Basis.lean`; here they are used
for `φ = L`. -/

/-- The span of the `T_y` with `φ(y) < n`. -/
noncomputable def lowOf (φ : W → ℕ) (n : ℕ) : Submodule ℤ[T;T⁻¹] H :=
  Submodule.span ℤ[T;T⁻¹] (hb.basis '' {y | φ y < n})

theorem basis_mem_lowOf {φ : W → ℕ} {y : W} {n : ℕ} (h : φ y < n) :
    hb.basis y ∈ hb.lowOf φ n :=
  Submodule.subset_span ⟨y, h, rfl⟩

theorem lowOf_mono (φ : W → ℕ) {m n : ℕ} (h : m ≤ n) : hb.lowOf φ m ≤ hb.lowOf φ n :=
  Submodule.span_mono (Set.image_mono fun _ hy => lt_of_lt_of_le hy h)

theorem lowOf_induction {φ : W → ℕ} {n : ℕ} {p : H → Prop}
    (hbasis : ∀ y, φ y < n → p (hb.basis y)) (hzero : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (a : ℤ[T;T⁻¹]) x, p x → p (a • x)) {x : H} (hx : x ∈ hb.lowOf φ n) : p x := by
  unfold lowOf at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact hbasis y hy
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul a x _ hx => exact hsmul a x hx

theorem repr_eq_zero_of_mem_lowOf {φ : W → ℕ} {n : ℕ} {x : H} (hx : x ∈ hb.lowOf φ n) {z : W}
    (hz : n ≤ φ z) : hb.basis.repr x z = 0 := by
  classical
  refine hb.lowOf_induction (p := fun x => hb.basis.repr x z = 0) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [hb.basis.repr_self, Finsupp.single_apply, ite_eq_right]
    rintro rfl
    omega
  · simp
  · intro x y hx hy
    rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  · intro a x hx
    rw [map_smul, Finsupp.smul_apply, hx, smul_zero]

theorem mem_lowOf_of_forall {φ : W → ℕ} {n : ℕ} {x : H}
    (h : ∀ z, hb.basis.repr x z ≠ 0 → φ z < n) : x ∈ hb.lowOf φ n := by
  rw [← hb.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun z hz =>
    Submodule.smul_mem _ _ (hb.basis_mem_lowOf (h z (Finsupp.mem_support_iff.mp hz)))

/-- A semilinear map `F` with `F(T_k) ≡ T_k` modulo the `T_y` with `φ(y) < φ(k)` preserves the
filtration. -/
theorem map_mem_lowOf {φ : W → ℕ} {τ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]} (F : H →ₛₗ[τ] H)
    (hF : ∀ k, F (hb.basis k) - hb.basis k ∈ hb.lowOf φ (φ k)) {n : ℕ} {x : H}
    (hx : x ∈ hb.lowOf φ n) : F x ∈ hb.lowOf φ n := by
  refine hb.lowOf_induction (p := fun x => F x ∈ hb.lowOf φ n) ?_ ?_ ?_ ?_ hx
  · intro y hy
    have e : F (hb.basis y) = (F (hb.basis y) - hb.basis y) + hb.basis y := by abel
    rw [e]
    exact Submodule.add_mem _ (hb.lowOf_mono φ (le_of_lt hy) (hF y)) (hb.basis_mem_lowOf hy)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x hx
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ hx

/-- For such a map `F` and `x` in the span of the `T_y` with `φ(y) ≤ n`: the coefficient of
`T_z`, `φ(z) = n`, in `F(x)` is the image of the coefficient of `T_z` in `x`. -/
theorem repr_map_of_mem_lowOf {φ : W → ℕ} {τ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]} (F : H →ₛₗ[τ] H)
    (hF : ∀ k, F (hb.basis k) - hb.basis k ∈ hb.lowOf φ (φ k)) {n : ℕ} {x : H}
    (hx : x ∈ hb.lowOf φ (n + 1)) {z : W} (hz : φ z = n) :
    hb.basis.repr (F x) z = τ (hb.basis.repr x z) := by
  classical
  refine hb.lowOf_induction (p := fun x => hb.basis.repr (F x) z = τ (hb.basis.repr x z))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    have hl := hb.repr_eq_zero_of_mem_lowOf (hF y) (z := z) (by omega)
    have e : F (hb.basis y) = (F (hb.basis y) - hb.basis y) + hb.basis y := by abel
    rw [e, map_add, Finsupp.add_apply, hl, zero_add, hb.basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp
  · intro x y hx hy
    simp only [map_add, Finsupp.add_apply, hx, hy]
  · intro a x hx
    simp only [map_smulₛₗ, Finsupp.smul_apply, smul_eq_mul, map_mul, hx, RingHom.id_apply]

/-! ### The bar involution is triangular for the weight filtration -/

/-- `T_s` raises the weight filtration by `L(s)`. -/
theorem simple_mul_mem_lowOf_weight {n : ℕ} {x : H} (hx : x ∈ hb.lowOf L.toFun n) (i : B) :
    hb.basis (cs.simple i) * x ∈ hb.lowOf L.toFun (n + L (cs.simple i)) := by
  classical
  refine hb.lowOf_induction
    (p := fun x => hb.basis (cs.simple i) * x ∈ hb.lowOf L.toFun (n + L (cs.simple i)))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    have hy' : L y < n := hy
    rw [hb.simple_mul_basis y i]
    refine Submodule.add_mem _ (hb.basis_mem_lowOf ?_) ?_
    · have h1 := L.map_simple_mul_le i y
      show L (cs.simple i * y) < n + L (cs.simple i)
      omega
    · split_ifs
      · refine Submodule.smul_mem _ _ (hb.basis_mem_lowOf ?_)
        show L y < n + L (cs.simple i)
        omega
      · exact Submodule.zero_mem _
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro a x hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

/-- If `sw < w`, then `T̄_w = (T_s - ξ_s) T̄_{sw}`. -/
theorem bar_basis_eq_of_isLeftDescent {w : W} {i : B} (hi : cs.IsLeftDescent w i) :
    hb.bar (hb.basis w) =
      (hb.basis (cs.simple i) - L.xi i • (1 : H)) * hb.bar (hb.basis (cs.simple i * w)) := by
  have e2 : hb.bar (hb.basis (cs.simple i)) = hb.basis (cs.simple i) - L.xi i • (1 : H) :=
    hb.barₗ_simple i
  conv_lhs => rw [hb.basis_eq_simple_mul hi]
  rw [map_mul, e2]

/-- `T̄_w ≡ T_w` modulo the `T_y` with `L(y) < L(w)`. -/
theorem bar_basis_sub_mem_lowOf_weight : ∀ (n : ℕ) (w : W), cs.length w = n →
    hb.bar (hb.basis w) - hb.basis w ∈ hb.lowOf L.toFun (L w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw
  by_cases h1 : w = 1
  · subst h1
    rw [hb.basis_one, map_one, sub_self]
    exact Submodule.zero_mem _
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
  have hlen := cs.isLeftDescent_iff.mp hi
  have hlt : cs.length (cs.simple i * w) < n := by omega
  have ih' := ih _ hlt (cs.simple i * w) rfl
  have hL : L w = L (cs.simple i) + L (cs.simple i * w) := L.map_eq_of_isLeftDescent hi
  have hpos := L.simple_pos i
  have e : hb.bar (hb.basis w) - hb.basis w =
      hb.basis (cs.simple i) *
          (hb.bar (hb.basis (cs.simple i * w)) - hb.basis (cs.simple i * w)) -
        L.xi i • hb.bar (hb.basis (cs.simple i * w)) := by
    rw [hb.bar_basis_eq_of_isLeftDescent hi, sub_mul, smul_mul_assoc, one_mul, mul_sub,
      ← hb.basis_eq_simple_mul hi]
    abel
  rw [e]
  refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
  · exact hb.lowOf_mono _ (by omega) (hb.simple_mul_mem_lowOf_weight ih' i)
  · have e3 : hb.bar (hb.basis (cs.simple i * w)) =
        (hb.bar (hb.basis (cs.simple i * w)) - hb.basis (cs.simple i * w)) +
          hb.basis (cs.simple i * w) := by abel
    rw [e3]
    refine Submodule.add_mem _ (hb.lowOf_mono _ (by omega) ih') (hb.basis_mem_lowOf ?_)
    show L (cs.simple i * w) < L w
    omega

theorem barₗ_basis_sub_mem_lowOf_weight (k : W) :
    hb.barₗ (hb.basis k) - hb.basis k ∈ hb.lowOf L.toFun (L k) :=
  hb.bar_basis_sub_mem_lowOf_weight _ k rfl

/-- `c_w ≡ T_w` modulo the `T_y` with `L(y) < L(w)`. -/
theorem kl_sub_basis_mem_lowOf_weight (w : W) :
    hb.kl w - hb.basis w ∈ hb.lowOf L.toFun (L w) := by
  classical
  refine hb.mem_lowOf_of_forall fun z hz => ?_
  by_contra hlt
  rw [not_lt] at hlt
  -- a term of greatest weight
  have hsupp : (hb.basis.repr (hb.kl w - hb.basis w)).support.Nonempty :=
    ⟨z, Finsupp.mem_support_iff.mpr hz⟩
  obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_max_image _ (fun y => L.toFun y) hsupp
  have hwz₀ : L.toFun w ≤ L.toFun z₀ := le_trans hlt (hmax z (Finsupp.mem_support_iff.mpr hz))
  have hlow : hb.kl w - hb.basis w ∈ hb.lowOf L.toFun (L.toFun z₀ + 1) :=
    hb.mem_lowOf_of_forall fun y hy =>
      Nat.lt_succ_of_le (hmax y (Finsupp.mem_support_iff.mpr hy))
  have htop := hb.repr_map_of_mem_lowOf hb.barₗ hb.barₗ_basis_sub_mem_lowOf_weight hlow
    (z := z₀) rfl
  -- `y - ȳ = T̄_w - T_w` for `y = c_w - T_w`
  have hdiff : (hb.kl w - hb.basis w) - hb.barₗ (hb.kl w - hb.basis w) =
      hb.bar (hb.basis w) - hb.basis w := by
    have h1 : hb.barₗ (hb.kl w - hb.basis w) = hb.kl w - hb.bar (hb.basis w) := by
      show hb.bar (hb.kl w - hb.basis w) = _
      rw [map_sub, hb.bar_kl]
    rw [h1]
    abel
  have h0 : hb.basis.repr ((hb.kl w - hb.basis w) - hb.barₗ (hb.kl w - hb.basis w)) z₀ = 0 := by
    rw [hdiff]
    exact hb.repr_eq_zero_of_mem_lowOf (hb.bar_basis_sub_mem_lowOf_weight _ w rfl) hwz₀
  rw [map_sub, Finsupp.sub_apply, htop, sub_eq_zero] at h0
  exact (Finsupp.mem_support_iff.mp hz₀)
    (eq_zero_of_isNegative_of_barRing_eq (hb.isNegative_repr_kl_sub w z₀) h0.symm)

/-- If `T_y` occurs in `c_w` and `y ≠ w`, then `L(y) < L(w)`. -/
theorem weight_lt_of_repr_kl_ne_zero {w y : W} (h : hb.basis.repr (hb.kl w) y ≠ 0)
    (hne : y ≠ w) : L y < L w := by
  classical
  by_contra hlt
  have h0 := hb.repr_eq_zero_of_mem_lowOf (hb.kl_sub_basis_mem_lowOf_weight w) (z := y)
    (not_lt.mp hlt)
  rw [map_sub, Finsupp.sub_apply, hb.basis.repr_self, Finsupp.single_apply,
    ite_eq_right (Ne.symm hne), sub_zero] at h0
  exact h h0

/-! ### Valuations of the coefficients of `T̄_w` and of `c_w` -/

/-- The coefficient of `T_y` in `X` lies in `v^{k + L(y)} ℤ[v]`, for every `y`. -/
def ValCoeff (X : H) (k : ℤ) : Prop :=
  ∀ y, ValGE (hb.basis.repr X y) (k + (L y : ℤ))

/-- `T_s - ξ_s = T_s⁻¹` lowers the valuation filtration by `L(s)`. -/
theorem valCoeff_sub_mul {X : H} {k : ℤ} (hX : hb.ValCoeff X k) (i : B) :
    hb.ValCoeff ((hb.basis (cs.simple i) - L.xi i • (1 : H)) * X)
      (k - (L (cs.simple i) : ℤ)) := by
  classical
  intro y
  rw [sub_mul, smul_mul_assoc, one_mul, map_sub, Finsupp.sub_apply, hb.repr_simple_mul, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  by_cases hd : cs.IsLeftDescent y i
  · rw [ite_eq_left hd, add_sub_cancel_right]
    have hL := L.map_eq_of_isLeftDescent hd
    exact (hX (cs.simple i * y)).mono (by omega)
  · rw [ite_eq_right hd, add_zero]
    have hL := L.map_simple_mul_of_not_isLeftDescent hd
    refine ValGE.sub ((hX (cs.simple i * y)).mono (by omega)) ?_
    exact ((L.valGE_xi i).mul (hX y)).mono (by omega)

/-- The coefficient of `T_y` in `T̄_w` lies in `v^{L(y)-L(w)} ℤ[v]`. -/
theorem valCoeff_bar_basis : ∀ (n : ℕ) (w : W), cs.length w = n →
    hb.ValCoeff (hb.bar (hb.basis w)) (-(L w : ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  classical
  intro w hw
  by_cases h1 : w = 1
  · subst h1
    rw [hb.basis_one, map_one]
    intro y
    rw [← hb.basis_one, hb.basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact valGE_one.mono (by omega)
    · exact valGE_zero _
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
  have hlen := cs.isLeftDescent_iff.mp hi
  have hlt : cs.length (cs.simple i * w) < n := by omega
  have hL := L.map_eq_of_isLeftDescent hi
  rw [hb.bar_basis_eq_of_isLeftDescent hi]
  have h := hb.valCoeff_sub_mul (ih _ hlt (cs.simple i * w) rfl) i
  intro y
  exact (h y).mono (by omega)

/-- **Lusztig, Proposition 5.4(a)**, the bound on the lowest exponent:
`p_{y,w} ∈ v^{L(y)-L(w)} ℤ[v]`. -/
theorem valGE_repr_kl (w y : W) :
    ValGE (hb.basis.repr (hb.kl w) y) ((L y : ℤ) - (L w : ℤ)) := by
  classical
  have e : hb.kl w = ∑ z ∈ (hb.basis.repr (hb.kl w)).support,
      barRing (hb.basis.repr (hb.kl w) z) • hb.bar (hb.basis z) := by
    conv_lhs => rw [← hb.bar_kl w, ← hb.basis.linearCombination_repr (hb.kl w)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hb.bar_smul]
  rw [e, map_sum, Finsupp.finsetSum_apply]
  refine ValGE.sum fun z hz => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hz' := Finsupp.mem_support_iff.mp hz
  have hLz : L z ≤ L w := by
    by_cases hzw : z = w
    · rw [hzw]
    · exact (hb.weight_lt_of_repr_kl_ne_zero hz' hzw).le
  have h1 : ValGE (barRing (hb.basis.repr (hb.kl w) z)) 0 := by
    have h := valGE_barRing_of_degLE (hb.degCoeff_kl w z)
    rwa [neg_zero] at h
  exact (h1.mul (hb.valCoeff_bar_basis _ z rfl y)).mono (by omega)

/-! ### The homomorphism `T_w ↦ v^{L(w)}` -/

/-- The linear map `ind : H → 𝒜` with `T_w ↦ v^{L(w)}`. It is the algebra homomorphism with
`T_s ↦ v^{L(s)}`; only the two properties below are needed. -/
noncomputable def ind : H →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  hb.basis.constr ℤ[T;T⁻¹] fun w => vT (L w : ℤ)

theorem ind_basis (w : W) : hb.ind (hb.basis w) = vT (L w : ℤ) :=
  hb.basis.constr_basis _ _ w

theorem ind_eq_sum (X : H) :
    hb.ind X = ∑ y ∈ (hb.basis.repr X).support, hb.basis.repr X y * vT (L y : ℤ) := by
  rw [ind, hb.basis.constr_apply]
  rfl

/-- `ind(T_s X) = v^{L(s)} ind(X)`. -/
theorem ind_simple_mul (i : B) (X : H) :
    hb.ind (hb.basis (cs.simple i) * X) = vT (L (cs.simple i) : ℤ) * hb.ind X := by
  classical
  have key : hb.ind.comp (LinearMap.mulLeft ℤ[T;T⁻¹] (hb.basis (cs.simple i))) =
      vT (L (cs.simple i) : ℤ) • hb.ind := by
    refine hb.basis.ext fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul,
      hb.ind_basis]
    by_cases hd : cs.IsLeftDescent w i
    · have hL := L.map_eq_of_isLeftDescent hd
      have hxi : L.xi i = vT (L (cs.simple i) : ℤ) - vT (-(L (cs.simple i) : ℤ)) := rfl
      have hTT := T_mul_T_neg (L (cs.simple i) : ℤ)
      have hT : vT (L w : ℤ) = vT (L (cs.simple i) : ℤ) * vT (L (cs.simple i * w) : ℤ) := by
        rw [← LaurentPolynomial.T_add, hL]
        push_cast
        rfl
      rw [hb.simple_mul_basis_of_isLeftDescent hd, map_add, map_smul, smul_eq_mul,
        hb.ind_basis, hb.ind_basis, hxi, hT]
      linear_combination (-(vT (L (cs.simple i * w) : ℤ))) * hTT
    · rw [hb.simple_mul_basis_of_not_isLeftDescent hd, hb.ind_basis,
        L.map_simple_mul_of_not_isLeftDescent hd, ← LaurentPolynomial.T_add]
      push_cast
      rfl
  have h := LinearMap.congr_fun key X
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
    smul_eq_mul] using h

theorem ind_bar_basis : ∀ (n : ℕ) (w : W), cs.length w = n →
    hb.ind (hb.bar (hb.basis w)) = vT (-(L w : ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw
  by_cases h1 : w = 1
  · subst h1
    rw [hb.basis_one, map_one, ← hb.basis_one, hb.ind_basis, L.map_one cs]
    simp
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
  have hlen := cs.isLeftDescent_iff.mp hi
  have hlt : cs.length (cs.simple i * w) < n := by omega
  have hL := L.map_eq_of_isLeftDescent hi
  have hxi : L.xi i = vT (L (cs.simple i) : ℤ) - vT (-(L (cs.simple i) : ℤ)) := rfl
  have hT : vT (-(L w : ℤ)) =
      vT (-(L (cs.simple i) : ℤ)) * vT (-(L (cs.simple i * w) : ℤ)) := by
    rw [← LaurentPolynomial.T_add, hL]
    push_cast
    rw [neg_add]
  rw [hb.bar_basis_eq_of_isLeftDescent hi, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul,
    smul_eq_mul, hb.ind_simple_mul, ih _ hlt _ rfl, hxi, hT]
  ring

/-- `ind` commutes with the bar involutions of `H` and of `𝒜`. -/
theorem ind_bar (X : H) : hb.ind (hb.bar X) = barRing (hb.ind X) := by
  refine hb.basis_induction (p := fun X => hb.ind (hb.bar X) = barRing (hb.ind X)) ?_ ?_ ?_ ?_ X
  · intro w
    rw [hb.ind_bar_basis _ w rfl, hb.ind_basis, barRing_T]
  · simp
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  · intro a x hx
    rw [hb.bar_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul, hx]

/-- The coefficient of `v^{L(w)}` in `ind(c_w) = ∑_y p_{y,w} v^{L(y)}` is `1`. -/
theorem coeff_ind_kl (w : W) : (hb.ind (hb.kl w)).coeff (L w : ℤ) = 1 := by
  classical
  have hmem : w ∈ (hb.basis.repr (hb.kl w)).support := by
    rw [Finsupp.mem_support_iff, hb.repr_kl_self]
    exact one_ne_zero
  rw [hb.ind_eq_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem w hmem]
  · rw [hb.repr_kl_self, one_mul, LaurentPolynomial.T_apply, ite_eq_left rfl]
  · intro y hy hne
    have hlt := hb.weight_lt_of_repr_kl_ne_zero (Finsupp.mem_support_iff.mp hy) hne
    rw [mul_comm, coeff_T_mul]
    exact hb.isNegative_repr_kl hne _ (by omega)

/-- The coefficient of `v^{-L(w)}` in `ind(c_w)` is `1`: `ind(c_w)` is invariant under
`v ↦ v⁻¹`. -/
theorem coeff_ind_kl_neg (w : W) : (hb.ind (hb.kl w)).coeff (-(L w : ℤ)) = 1 := by
  have h : barRing (hb.ind (hb.kl w)) = hb.ind (hb.kl w) := by rw [← hb.ind_bar, hb.bar_kl]
  rw [← h, coeff_barRing, neg_neg]
  exact hb.coeff_ind_kl w

/-- **Lusztig, Proposition 5.4(a)** for `x = 1`: the coefficient of `v^{-L(w)}` in `p_{1,w}` is
`1`. In particular `p_{1,w} ≠ 0`. -/
theorem coeff_repr_kl_one (w : W) : (hb.basis.repr (hb.kl w) 1).coeff (-(L w : ℤ)) = 1 := by
  classical
  have h := hb.coeff_ind_kl_neg w
  rw [hb.ind_eq_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single 1] at h
  · rwa [L.map_one cs, Nat.cast_zero, LaurentPolynomial.T_zero, mul_one] at h
  · intro y _ hne
    have hpos : 0 < L y := L.pos_of_ne_one hne
    rw [mul_comm, coeff_T_mul]
    exact hb.valGE_repr_kl w y _ (by omega)
  · intro h1
    rw [Finsupp.notMem_support_iff.mp h1, zero_mul]
    simp

end HeckeBasis

namespace KLData

variable {hb : HeckeBasis cs L H} (D : KLData hb)

/-! ### The leading term of `p_{1,z}` -/

theorem degLE_p (y w : W) : DegLE (D.p y w) 0 := by
  unfold KLData.p HeckeBasis.stdCoeff
  rw [D.c_eq]
  exact hb.degCoeff_kl w y

theorem isNegative_p {y w : W} (h : y ≠ w) : IsNegative (D.p y w) := by
  unfold KLData.p HeckeBasis.stdCoeff
  rw [D.c_eq]
  exact hb.isNegative_repr_kl h

/-- **Lusztig, Proposition 5.4(a)** for `x = 1`: the coefficient of `v^{-L(z)}` in `p_{1,z}` is
`1`. -/
theorem coeff_p_one (z : W) : (D.p 1 z).coeff (-(L z : ℤ)) = 1 := by
  unfold KLData.p HeckeBasis.stdCoeff
  rw [D.c_eq]
  exact hb.coeff_repr_kl_one z

theorem p_one_ne_zero (z : W) : D.p 1 z ≠ 0 := by
  intro h0
  have h := D.coeff_p_one z
  rw [h0] at h
  simp at h

/-- **Lusztig 14.1(a).** Every `p_{1,z}` has a leading term `n_z v^{-Δ(z)}` with `Δ(z) ≥ 0` and
`n_z ≠ 0`. -/
theorem hasLeadingTerms : D.HasLeadingTerms :=
  fun z => exists_leading_term (D.p_one_ne_zero z) (D.degLE_p 1 z)

/-- **Lusztig 14.1.** For `z ≠ 1`, `0 < Δ(z) ≤ L(z)`. -/
theorem IsLeading.pos_and_le {D : KLData hb} {z : W} (hz : z ≠ 1) {d : ℕ} {n : ℤ}
    (h : D.IsLeading z d n) : 0 < d ∧ d ≤ L z := by
  constructor
  · by_contra h0
    have hd : d = 0 := by omega
    subst hd
    have h1 := h.2.1
    rw [Nat.cast_zero, neg_zero, D.isNegative_p (Ne.symm hz) 0 le_rfl] at h1
    exact h.1 h1.symm
  · by_contra hlt
    have h1 := h.2.2 (-(L z : ℤ)) (by omega)
    rw [D.coeff_p_one] at h1
    exact one_ne_zero h1

end KLData

end LusztigBound
