/-
The Kazhdan–Lusztig basis (G. Lusztig, *Hecke algebras with unequal parameters*, Theorem 5.2):
for every `w ∈ W` there is a unique `c_w ∈ H` with `c̄_w = c_w` and `c_w ≡ T_w` modulo
`H_{<0} = ⊕_y 𝒜_{<0} T_y`. Moreover `c_w - T_w` is a combination of the `T_y` with
`ℓ(y) < ℓ(w)`.

The proof uses the filtration `H_{<n}` (the span of the `T_y` with `ℓ(y) < n`) instead of the
Bruhat order:

* `T̄_w ≡ T_w` modulo `H_{<ℓ(w)}` (`bar_basis_sub_mem_low`);
* for a semilinear map `F` with `F(T_k) ≡ T_k` modulo `H_{<ℓ(k)}`, the coefficient of `T_z` in
  `F(x)` is the image of the coefficient of `T_z` in `x` when `x ∈ H_{<ℓ(z)+1}`
  (`repr_map_of_mem_low`);
* if `x ∈ H_{<n}` and `x̄ = -x`, then `x = y - ȳ` for some `y ∈ H_{<n}` with coefficients in
  `𝒜_{<0}` (`exists_sub_bar_eq`): peel off the terms of greatest length, using that an element
  `b ∈ 𝒜` with `b̄ = -b` is `d - d̄` for its part `d` with negative exponents;
* existence: `c_w = T_w + y` with `T̄_w - T_w = y - ȳ`;
* uniqueness: an element with coefficients in `𝒜_{<0}` which is fixed by the bar involution is
  zero (look at a term of greatest length).
-/
import LusztigBound.KL.Bar

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-! ### The subgroup `𝒜_{<0}` and negative parts -/

theorem isNegative_iff_degLE {p : ℤ[T;T⁻¹]} : IsNegative p ↔ DegLE p (-1) :=
  ⟨fun h k hk => h k (by omega), fun h n hn => h n (by omega)⟩

theorem isNegative_zero : IsNegative 0 :=
  isNegative_iff_degLE.mpr (degLE_zero _)

theorem IsNegative.add {p q : ℤ[T;T⁻¹]} (hp : IsNegative p) (hq : IsNegative q) :
    IsNegative (p + q) :=
  isNegative_iff_degLE.mpr ((isNegative_iff_degLE.mp hp).add (isNegative_iff_degLE.mp hq))

theorem IsNegative.sub {p q : ℤ[T;T⁻¹]} (hp : IsNegative p) (hq : IsNegative q) :
    IsNegative (p - q) :=
  isNegative_iff_degLE.mpr ((isNegative_iff_degLE.mp hp).sub (isNegative_iff_degLE.mp hq))

/-- `𝒜_{<0} 𝒜_{≤0} ⊆ 𝒜_{<0}`. -/
theorem IsNegative.mul_degLE {p q : ℤ[T;T⁻¹]} (hp : IsNegative p) (hq : DegLE q 0) :
    IsNegative (p * q) :=
  isNegative_iff_degLE.mpr (by simpa using (isNegative_iff_degLE.mp hp).mul hq)

theorem IsNegative.degLE {p : ℤ[T;T⁻¹]} (hp : IsNegative p) : DegLE p 0 :=
  (isNegative_iff_degLE.mp hp).mono (by omega)

/-- The part of `p` with negative exponents. -/
noncomputable def negPart (p : ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.ofCoeff (p.coeff.filter fun n => n < 0)

theorem coeff_negPart (p : ℤ[T;T⁻¹]) (n : ℤ) :
    (negPart p).coeff n = if n < 0 then p.coeff n else 0 := by
  unfold negPart
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]

theorem negPart_zero : negPart 0 = 0 := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n => ?_)
  rw [coeff_negPart]
  split_ifs <;> rfl

theorem isNegative_negPart (p : ℤ[T;T⁻¹]) : IsNegative (negPart p) := fun n hn => by
  rw [coeff_negPart, ite_eq_right (by omega)]

/-- If `b̄ = -b`, then `b = d - d̄`, where `d` is the part of `b` with negative exponents. -/
theorem negPart_sub_barRing {b : ℤ[T;T⁻¹]} (hb : barRing b = -b) :
    negPart b - barRing (negPart b) = b := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n => ?_)
  have hcoeff : ∀ m : ℤ, b.coeff (-m) = -b.coeff m := fun m => by
    have h := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff m) hb
    simpa only [coeff_barRing, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] using h
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_barRing, coeff_negPart,
    coeff_negPart]
  rcases lt_trichotomy n 0 with hn | hn | hn
  · rw [ite_eq_left hn, ite_eq_right (by omega), sub_zero]
  · subst hn
    have h0 := hcoeff 0
    rw [neg_zero] at h0
    rw [ite_eq_right (lt_irrefl _), ite_eq_right (by simp), sub_zero]
    omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), hcoeff n]
    ring

/-- An element of `𝒜_{<0}` fixed by `¯` is zero. -/
theorem eq_zero_of_isNegative_of_barRing_eq {p : ℤ[T;T⁻¹]} (hp : IsNegative p)
    (h : barRing p = p) : p = 0 := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n => ?_)
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hn : 0 ≤ n
  · exact hp n hn
  · have h1 := congrArg (fun q : ℤ[T;T⁻¹] => q.coeff n) h
    simp only [coeff_barRing] at h1
    rw [← h1]
    exact hp (-n) (by omega)

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-! ### The length filtration -/

/-- `H_{<n}`: the span of the `T_y` with `ℓ(y) < n`. -/
noncomputable def low (n : ℕ) : Submodule ℤ[T;T⁻¹] H :=
  Submodule.span ℤ[T;T⁻¹] (hb.basis '' {y | cs.length y < n})

theorem basis_mem_low {y : W} {n : ℕ} (h : cs.length y < n) : hb.basis y ∈ hb.low n :=
  Submodule.subset_span ⟨y, h, rfl⟩

theorem low_mono {m n : ℕ} (h : m ≤ n) : hb.low m ≤ hb.low n :=
  Submodule.span_mono (Set.image_mono fun _ hy => lt_of_lt_of_le hy h)

/-- Induction on the elements of `H_{<n}`. -/
theorem low_induction {n : ℕ} {p : H → Prop} (hbasis : ∀ y, cs.length y < n → p (hb.basis y))
    (hzero : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (a : ℤ[T;T⁻¹]) x, p x → p (a • x)) {x : H} (hx : x ∈ hb.low n) : p x := by
  unfold low at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact hbasis y hy
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul a x _ hx => exact hsmul a x hx

/-- The coefficients of an element of `H_{<n}` vanish at the elements of length `≥ n`. -/
theorem repr_eq_zero_of_mem_low {n : ℕ} {x : H} (hx : x ∈ hb.low n) {z : W}
    (hz : n ≤ cs.length z) : hb.basis.repr x z = 0 := by
  classical
  refine hb.low_induction (p := fun x => hb.basis.repr x z = 0) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [hb.basis.repr_self, Finsupp.single_apply, ite_eq_right]
    rintro rfl
    omega
  · simp
  · intro x y hx hy
    rw [map_add, Finsupp.add_apply, hx, hy, add_zero]
  · intro a x hx
    rw [map_smul, Finsupp.smul_apply, hx, smul_zero]

/-- An element whose coefficients vanish at the elements of length `≥ n` lies in `H_{<n}`. -/
theorem mem_low_of_forall {n : ℕ} {x : H}
    (h : ∀ z, hb.basis.repr x z ≠ 0 → cs.length z < n) : x ∈ hb.low n := by
  rw [← hb.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun z hz =>
    Submodule.smul_mem _ _ (hb.basis_mem_low (h z (Finsupp.mem_support_iff.mp hz)))

/-- `T_s H_{<n} ⊆ H_{<n+1}`. -/
theorem simple_mul_mem_low {n : ℕ} {x : H} (hx : x ∈ hb.low n) (i : B) :
    hb.basis (cs.simple i) * x ∈ hb.low (n + 1) := by
  classical
  refine hb.low_induction (p := fun x => hb.basis (cs.simple i) * x ∈ hb.low (n + 1))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [hb.simple_mul_basis y i]
    refine Submodule.add_mem _ (hb.basis_mem_low ?_) ?_
    · have h1 := cs.length_mul_le (cs.simple i) y
      rw [cs.length_simple] at h1
      omega
    · split_ifs
      · exact Submodule.smul_mem _ _ (hb.basis_mem_low (by omega))
      · exact Submodule.zero_mem _
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro a x hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx

/-! ### Triangular semilinear maps -/

/-- A semilinear map `F` with `F(T_k) ≡ T_k` modulo `H_{<ℓ(k)}` preserves the filtration. -/
theorem map_mem_low {τ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]} (F : H →ₛₗ[τ] H)
    (hF : ∀ k, F (hb.basis k) - hb.basis k ∈ hb.low (cs.length k)) {n : ℕ} {x : H}
    (hx : x ∈ hb.low n) : F x ∈ hb.low n := by
  refine hb.low_induction (p := fun x => F x ∈ hb.low n) ?_ ?_ ?_ ?_ hx
  · intro y hy
    have e : F (hb.basis y) = (F (hb.basis y) - hb.basis y) + hb.basis y := by abel
    rw [e]
    exact Submodule.add_mem _ (hb.low_mono (le_of_lt hy) (hF y)) (hb.basis_mem_low hy)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x hx
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ hx

/-- For a semilinear map `F` with `F(T_k) ≡ T_k` modulo `H_{<ℓ(k)}` and `x ∈ H_{<n+1}`: the
coefficient of `T_z`, `ℓ(z) = n`, in `F(x)` is the image of the coefficient of `T_z` in `x`. -/
theorem repr_map_of_mem_low {τ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]} (F : H →ₛₗ[τ] H)
    (hF : ∀ k, F (hb.basis k) - hb.basis k ∈ hb.low (cs.length k)) {n : ℕ} {x : H}
    (hx : x ∈ hb.low (n + 1)) {z : W} (hz : cs.length z = n) :
    hb.basis.repr (F x) z = τ (hb.basis.repr x z) := by
  classical
  refine hb.low_induction (p := fun x => hb.basis.repr (F x) z = τ (hb.basis.repr x z))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    have hl := hb.repr_eq_zero_of_mem_low (hF y) (z := z) (by omega)
    have e : F (hb.basis y) = (F (hb.basis y) - hb.basis y) + hb.basis y := by abel
    rw [e, map_add, Finsupp.add_apply, hl, zero_add, hb.basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp
  · intro x y hx hy
    simp only [map_add, Finsupp.add_apply, hx, hy]
  · intro a x hx
    simp only [map_smulₛₗ, Finsupp.smul_apply, smul_eq_mul, map_mul, hx, RingHom.id_apply]

/-! ### The bar involution is triangular -/

/-- `T̄_w ≡ T_w` modulo `H_{<ℓ(w)}`. -/
theorem bar_basis_sub_mem_low : ∀ (n : ℕ) (w : W), cs.length w = n →
    hb.bar (hb.basis w) - hb.basis w ∈ hb.low n := by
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
  -- `T̄_w = (T_s - ξ_s) T̄_{sw}`
  have e : hb.bar (hb.basis w) - hb.basis w =
      hb.basis (cs.simple i) *
          (hb.bar (hb.basis (cs.simple i * w)) - hb.basis (cs.simple i * w)) -
        L.xi i • hb.bar (hb.basis (cs.simple i * w)) := by
    have e1 : hb.bar (hb.basis w) =
        hb.bar (hb.basis (cs.simple i)) * hb.bar (hb.basis (cs.simple i * w)) := by
      conv_lhs => rw [hb.basis_eq_simple_mul hi]
      exact map_mul hb.bar _ _
    have e2 : hb.bar (hb.basis (cs.simple i)) = hb.basis (cs.simple i) - L.xi i • (1 : H) :=
      hb.barₗ_simple i
    rw [e1, e2, sub_mul, smul_mul_assoc, one_mul, mul_sub, ← hb.basis_eq_simple_mul hi]
    abel
  rw [e]
  have hn : cs.length (cs.simple i * w) + 1 = n := by omega
  refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
  · rw [← hn]
    exact hb.simple_mul_mem_low ih' i
  · have e3 : hb.bar (hb.basis (cs.simple i * w)) =
        (hb.bar (hb.basis (cs.simple i * w)) - hb.basis (cs.simple i * w)) +
          hb.basis (cs.simple i * w) := by abel
    rw [e3]
    exact Submodule.add_mem _ (hb.low_mono (by omega) ih') (hb.basis_mem_low hlt)

theorem barₗ_basis_sub_mem_low (k : W) :
    hb.barₗ (hb.basis k) - hb.basis k ∈ hb.low (cs.length k) :=
  hb.bar_basis_sub_mem_low _ k rfl

/-! ### Solving `x = y - ȳ` -/

/-- If `x ∈ H_{<n}` and `x̄ = -x`, then `x = y - ȳ` for some `y ∈ H_{<n}` whose coefficients lie
in `𝒜_{<0}`. -/
theorem exists_sub_bar_eq : ∀ (n : ℕ) (x : H), x ∈ hb.low n → hb.bar x = -x →
    ∃ y ∈ hb.low n, (∀ z, IsNegative (hb.basis.repr y z)) ∧ x = y - hb.bar y := by
  intro n
  induction n with
  | zero =>
    intro x hx _
    have hx0 : x = 0 := by
      refine hb.basis.repr.injective (Finsupp.ext fun z => ?_)
      rw [hb.repr_eq_zero_of_mem_low hx (Nat.zero_le _), map_zero, Finsupp.zero_apply]
    refine ⟨0, Submodule.zero_mem _, fun z => ?_, ?_⟩
    · rw [map_zero, Finsupp.zero_apply]
      exact isNegative_zero
    · rw [hx0, map_zero, sub_zero]
  | succ n ih =>
    intro x hx hbar
    classical
    -- the terms of length `n`: `y₁ = ∑_{ℓ(z) = n} d(x_z) T_z`
    obtain ⟨y₁, hrepr⟩ : ∃ y₁ : H, ∀ z, hb.basis.repr y₁ z =
        if cs.length z = n then negPart (hb.basis.repr x z) else 0 := by
      refine ⟨Finsupp.linearCombination ℤ[T;T⁻¹] hb.basis
        (Finsupp.mapRange negPart negPart_zero
          ((hb.basis.repr x).filter fun z => cs.length z = n)), fun z => ?_⟩
      rw [hb.basis.repr_linearCombination, Finsupp.mapRange_apply, Finsupp.filter_apply]
      split_ifs
      · rfl
      · exact negPart_zero
    have hy₁low : y₁ ∈ hb.low (n + 1) := hb.mem_low_of_forall fun z hz => by
      rw [hrepr] at hz
      by_contra hlen
      exact hz (ite_eq_right (by omega))
    have hby₁low : hb.bar y₁ ∈ hb.low (n + 1) :=
      hb.map_mem_low hb.barₗ hb.barₗ_basis_sub_mem_low hy₁low
    -- at the elements of length `n`, the coefficient `b` of `x` satisfies `b̄ = -b`
    have hanti : ∀ z, cs.length z = n →
        barRing (hb.basis.repr x z) = -hb.basis.repr x z := by
      intro z hz
      have h1 := hb.repr_map_of_mem_low hb.barₗ hb.barₗ_basis_sub_mem_low hx hz
      have h2 : hb.barₗ x = -x := hbar
      rw [h2, map_neg, Finsupp.neg_apply] at h1
      exact h1.symm
    -- `x' = x - (y₁ - ȳ₁)` lies in `H_{<n}`
    have hx'low : x - (y₁ - hb.bar y₁) ∈ hb.low n := by
      refine hb.mem_low_of_forall fun z hz => ?_
      by_contra hlen
      apply hz
      rw [map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply]
      rcases Nat.lt_or_ge n (cs.length z) with hgt | hle
      · rw [hb.repr_eq_zero_of_mem_low hx (by omega),
          hb.repr_eq_zero_of_mem_low hy₁low (by omega),
          hb.repr_eq_zero_of_mem_low hby₁low (by omega)]
        simp
      · have hzn : cs.length z = n := by omega
        have h1 : hb.basis.repr (hb.bar y₁) z = barRing (hb.basis.repr y₁ z) :=
          hb.repr_map_of_mem_low hb.barₗ hb.barₗ_basis_sub_mem_low hy₁low hzn
        rw [h1, hrepr, ite_eq_left hzn, negPart_sub_barRing (hanti z hzn), sub_self]
    have hx'bar : hb.bar (x - (y₁ - hb.bar y₁)) = -(x - (y₁ - hb.bar y₁)) := by
      rw [map_sub, map_sub, hb.bar_bar, hbar]
      abel
    obtain ⟨y', hy'low, hy'neg, hy'⟩ := ih _ hx'low hx'bar
    refine ⟨y₁ + y', Submodule.add_mem _ hy₁low (hb.low_mono (Nat.le_succ n) hy'low),
      fun z => ?_, ?_⟩
    · rw [map_add, Finsupp.add_apply, hrepr]
      refine IsNegative.add ?_ (hy'neg z)
      split_ifs
      · exact isNegative_negPart _
      · exact isNegative_zero
    · rw [map_add]
      have e : x = (x - (y₁ - hb.bar y₁)) + (y₁ - hb.bar y₁) := by abel
      rw [e, hy']
      abel

/-! ### The Kazhdan–Lusztig basis -/

/-- **Existence** (Lusztig, Theorem 5.2): there is `c_w` with `c̄_w = c_w`, `c_w ≡ T_w` modulo
`H_{<ℓ(w)}`, and the coefficients of `c_w - T_w` in `𝒜_{<0}`. -/
theorem exists_kl (w : W) : ∃ c : H, hb.bar c = c ∧ c - hb.basis w ∈ hb.low (cs.length w) ∧
    ∀ y, IsNegative (hb.basis.repr (c - hb.basis w) y) := by
  have hx := hb.bar_basis_sub_mem_low _ w rfl
  have hbar : hb.bar (hb.bar (hb.basis w) - hb.basis w) =
      -(hb.bar (hb.basis w) - hb.basis w) := by
    rw [map_sub, hb.bar_bar]
    abel
  obtain ⟨y, hylow, hyneg, hxy⟩ := hb.exists_sub_bar_eq _ _ hx hbar
  have e : hb.basis w + y - hb.basis w = y := by abel
  refine ⟨hb.basis w + y, ?_, ?_, ?_⟩
  · have e1 : hb.bar (hb.basis w) = hb.basis w + (y - hb.bar y) := by
      rw [← hxy]
      abel
    rw [map_add, e1]
    abel
  · rw [e]
    exact hylow
  · intro z
    rw [e]
    exact hyneg z

/-- The Kazhdan–Lusztig element `c_w`. -/
noncomputable def kl (w : W) : H :=
  Classical.choose (hb.exists_kl w)

/-- `c̄_w = c_w`. -/
theorem bar_kl (w : W) : hb.bar (hb.kl w) = hb.kl w :=
  (Classical.choose_spec (hb.exists_kl w)).1

/-- `c_w ≡ T_w` modulo `H_{<ℓ(w)}`. -/
theorem kl_sub_basis_mem_low (w : W) : hb.kl w - hb.basis w ∈ hb.low (cs.length w) :=
  (Classical.choose_spec (hb.exists_kl w)).2.1

/-- The coefficients of `c_w - T_w` lie in `𝒜_{<0}`. -/
theorem isNegative_repr_kl_sub (w y : W) : IsNegative (hb.basis.repr (hb.kl w - hb.basis w) y) :=
  (Classical.choose_spec (hb.exists_kl w)).2.2 y

/-- The elements `c_w` form a Kazhdan–Lusztig basis in the sense of `HeckeBasis.IsKL`. -/
theorem isKL_kl : hb.IsKL hb.bar hb.kl :=
  fun w => ⟨hb.bar_kl w, hb.isNegative_repr_kl_sub w⟩

/-- An element of `H_{<0}` which is fixed by the bar involution is zero. -/
theorem eq_zero_of_bar_eq_of_isNegative {δ : H} (hbar : hb.bar δ = δ)
    (hneg : ∀ z, IsNegative (hb.basis.repr δ z)) : δ = 0 := by
  classical
  by_contra hne
  have hsupp : (hb.basis.repr δ).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    exact hne (hb.basis.repr.injective (by rw [h0, map_zero]))
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image _ (fun y => cs.length y) hsupp
  have hlow : δ ∈ hb.low (cs.length z + 1) := hb.mem_low_of_forall fun y hy =>
    Nat.lt_succ_of_le (hmax y (Finsupp.mem_support_iff.mpr hy))
  have htop := hb.repr_map_of_mem_low hb.barₗ hb.barₗ_basis_sub_mem_low hlow (z := z) rfl
  have h2 : hb.barₗ δ = δ := hbar
  rw [h2] at htop
  exact (Finsupp.mem_support_iff.mp hz)
    (eq_zero_of_isNegative_of_barRing_eq (hneg z) htop.symm)

/-- **Uniqueness** (Lusztig, Theorem 5.2): a family `c` with `c̄_w = c_w` and `c_w ≡ T_w` modulo
`H_{<0}` is the family of the Kazhdan–Lusztig elements. -/
theorem eq_kl_of_isKL {θ : H →+* H} (hθ : hb.IsBar θ) {c : W → H} (hc : hb.IsKL θ c) :
    c = hb.kl := by
  have hθ' := hb.eq_bar_of_isBar hθ
  subst hθ'
  funext w
  have hδ := hb.eq_zero_of_bar_eq_of_isNegative (δ := c w - hb.kl w)
    (by rw [map_sub, (hc w).1, hb.bar_kl]) (fun z => by
      have e : c w - hb.kl w = (c w - hb.basis w) - (hb.kl w - hb.basis w) := by abel
      rw [e, map_sub, Finsupp.sub_apply]
      exact ((hc w).2 z).sub (hb.isNegative_repr_kl_sub w z))
  exact sub_eq_zero.mp hδ

end HeckeBasis

end LusztigBound
