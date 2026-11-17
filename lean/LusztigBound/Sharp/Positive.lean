/-
Degrees of Laurent polynomials with positive leading coefficient.

This is the degree calculus behind Lemma 2.1 of

  Qiyue Tang, *Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210,

where it is stated for "positive fold polynomials" (polynomials in the `ξ_s = v^{L(s)} - v^{-L(s)}`
with nonnegative integer coefficients). All that the degree arguments of the paper use is that
such a Laurent polynomial is zero or has a positive leading coefficient, and that this property
is stable under sums and products; so leading terms cannot cancel.
-/
import LusztigBound.Reduction.Hecke

namespace LusztigBound

open scoped LaurentPolynomial

/-- All exponents of `v` occurring in `p` are `≤ n`: `deg p ≤ n`. -/
def DegLE (p : ℤ[T;T⁻¹]) (n : ℤ) : Prop :=
  ∀ k, n < k → p.coeff k = 0

/-- `p` has degree `d` and a positive leading coefficient. -/
def Top (p : ℤ[T;T⁻¹]) (d : ℤ) : Prop :=
  0 < p.coeff d ∧ DegLE p d

/-- `p` is zero or has a positive leading coefficient. -/
def PosLead (p : ℤ[T;T⁻¹]) : Prop :=
  p = 0 ∨ ∃ d, Top p d

/-- `p` is monic of degree `d`. -/
def MonicDeg (p : ℤ[T;T⁻¹]) (d : ℤ) : Prop :=
  p.coeff d = 1 ∧ DegLE p d

/-! ### `DegLE` -/

theorem DegLE.mono {p : ℤ[T;T⁻¹]} {m n : ℤ} (h : DegLE p m) (hmn : m ≤ n) : DegLE p n :=
  fun k hk => h k (lt_of_le_of_lt hmn hk)

theorem degLE_zero (n : ℤ) : DegLE 0 n := fun _ _ => rfl

theorem DegLE.add {p q : ℤ[T;T⁻¹]} {n : ℤ} (hp : DegLE p n) (hq : DegLE q n) :
    DegLE (p + q) n := fun k hk => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp k hk, hq k hk, add_zero]

theorem DegLE.sub {p q : ℤ[T;T⁻¹]} {n : ℤ} (hp : DegLE p n) (hq : DegLE q n) :
    DegLE (p - q) n := fun k hk => by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hp k hk, hq k hk, sub_zero]

theorem DegLE.sum {ι : Type*} {s : Finset ι} {f : ι → ℤ[T;T⁻¹]} {n : ℤ}
    (h : ∀ i ∈ s, DegLE (f i) n) : DegLE (∑ i ∈ s, f i) n := fun k hk => by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi k hk

/-- The convolution formula for the coefficients of a product. -/
theorem coeff_mul_eq_sum (p q : ℤ[T;T⁻¹]) (m : ℤ) :
    (p * q).coeff m = ∑ k ∈ p.coeff.support, p.coeff k * q.coeff (m - k) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
  rw [Finsupp.sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m - k)]
  intro m' _
  constructor <;> intro h <;> omega

theorem DegLE.mul {p q : ℤ[T;T⁻¹]} {d e : ℤ} (hp : DegLE p d) (hq : DegLE q e) :
    DegLE (p * q) (d + e) := fun m hm => by
  rw [coeff_mul_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : d < k
  · rw [hp k hk, zero_mul]
  · rw [hq (m - k) (by omega), mul_zero]

/-- The coefficient of `v^{d+e}` in a product of polynomials of degrees `≤ d` and `≤ e`. -/
theorem coeff_mul_top {p q : ℤ[T;T⁻¹]} {d e : ℤ} (hp : DegLE p d) (hq : DegLE q e) :
    (p * q).coeff (d + e) = p.coeff d * q.coeff e := by
  rw [coeff_mul_eq_sum]
  by_cases hd : d ∈ p.coeff.support
  · rw [Finset.sum_eq_single d]
    · rw [add_sub_cancel_left]
    · intro k _ hkd
      by_cases hk : d < k
      · rw [hp k hk, zero_mul]
      · rw [hq (d + e - k) (by omega), mul_zero]
    · intro h
      exact absurd hd h
  · have h0 : p.coeff d = 0 := by simpa using hd
    rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hkd : d < k
    · rw [hp k hkd, zero_mul]
    · have hne : k ≠ d := fun h => hd (h ▸ hk)
      rw [hq (d + e - k) (by omega), mul_zero]

theorem degLE_one : DegLE (1 : ℤ[T;T⁻¹]) 0 := fun k hk => by
  by_contra h
  have := (coeff_one_ne_zero_iff k).mp h
  omega

theorem coeff_one_zero' : (1 : ℤ[T;T⁻¹]).coeff 0 = 1 := by
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, ite_eq_left rfl]

theorem degLE_T (n : ℤ) : DegLE (LaurentPolynomial.T n : ℤ[T;T⁻¹]) n := fun k hk => by
  rw [LaurentPolynomial.T_apply, ite_eq_right (by omega)]

/-! ### `Top` and `MonicDeg` -/

theorem MonicDeg.top {p : ℤ[T;T⁻¹]} {d : ℤ} (h : MonicDeg p d) : Top p d :=
  ⟨by rw [h.1]; exact one_pos, h.2⟩

theorem Top.degLE {p : ℤ[T;T⁻¹]} {d : ℤ} (h : Top p d) : DegLE p d := h.2

theorem Top.ne_zero {p : ℤ[T;T⁻¹]} {d : ℤ} (h : Top p d) : p ≠ 0 := by
  rintro rfl
  have := h.1
  simp at this

/-- If `p` has degree `d` and `deg p ≤ n`, then `d ≤ n`. -/
theorem Top.le_of_degLE {p : ℤ[T;T⁻¹]} {d n : ℤ} (h : Top p d) (hn : DegLE p n) : d ≤ n := by
  by_contra hlt
  have := hn d (by omega)
  have := h.1
  omega

theorem Top.unique {p : ℤ[T;T⁻¹]} {d e : ℤ} (h : Top p d) (h' : Top p e) : d = e :=
  le_antisymm (h.le_of_degLE h'.2) (h'.le_of_degLE h.2)

theorem Top.mul {p q : ℤ[T;T⁻¹]} {d e : ℤ} (hp : Top p d) (hq : Top q e) :
    Top (p * q) (d + e) :=
  ⟨by rw [coeff_mul_top hp.2 hq.2]; exact mul_pos hp.1 hq.1, hp.2.mul hq.2⟩

theorem MonicDeg.mul {p q : ℤ[T;T⁻¹]} {d e : ℤ} (hp : MonicDeg p d) (hq : MonicDeg q e) :
    MonicDeg (p * q) (d + e) :=
  ⟨by rw [coeff_mul_top hp.2 hq.2, hp.1, hq.1, mul_one], hp.2.mul hq.2⟩

theorem monicDeg_one : MonicDeg (1 : ℤ[T;T⁻¹]) 0 := ⟨coeff_one_zero', degLE_one⟩

theorem Top.pow {p : ℤ[T;T⁻¹]} {d : ℤ} (hp : Top p d) (n : ℕ) : Top (p ^ n) (n * d) := by
  induction n with
  | zero => simpa using monicDeg_one.top
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul hp
    rwa [show (n : ℤ) * d + d = ((n + 1 : ℕ) : ℤ) * d by push_cast; ring] at this

theorem Top.add {p q : ℤ[T;T⁻¹]} {d e : ℤ} (hp : Top p d) (hq : Top q e) :
    Top (p + q) (max d e) := by
  refine ⟨?_, (hp.2.mono (le_max_left d e)).add (hq.2.mono (le_max_right d e))⟩
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rcases lt_trichotomy d e with h | h | h
  · rw [max_eq_right h.le, hp.2 e h, zero_add]
    exact hq.1
  · subst h
    rw [max_self]
    exact add_pos hp.1 hq.1
  · rw [max_eq_left h.le, hq.2 d h, add_zero]
    exact hp.1

/-! ### `PosLead` -/

theorem posLead_zero : PosLead 0 := Or.inl rfl

theorem Top.posLead {p : ℤ[T;T⁻¹]} {d : ℤ} (h : Top p d) : PosLead p := Or.inr ⟨d, h⟩

theorem MonicDeg.posLead {p : ℤ[T;T⁻¹]} {d : ℤ} (h : MonicDeg p d) : PosLead p := h.top.posLead

theorem posLead_one : PosLead 1 := monicDeg_one.posLead

theorem PosLead.add {p q : ℤ[T;T⁻¹]} (hp : PosLead p) (hq : PosLead q) : PosLead (p + q) := by
  rcases hp with rfl | ⟨d, hd⟩
  · rwa [zero_add]
  rcases hq with rfl | ⟨e, he⟩
  · rw [add_zero]
    exact hd.posLead
  exact (hd.add he).posLead

theorem PosLead.mul {p q : ℤ[T;T⁻¹]} (hp : PosLead p) (hq : PosLead q) : PosLead (p * q) := by
  rcases hp with rfl | ⟨d, hd⟩
  · rw [zero_mul]
    exact posLead_zero
  rcases hq with rfl | ⟨e, he⟩
  · rw [mul_zero]
    exact posLead_zero
  exact (hd.mul he).posLead

theorem PosLead.sum {ι : Type*} {s : Finset ι} {f : ι → ℤ[T;T⁻¹]}
    (h : ∀ i ∈ s, PosLead (f i)) : PosLead (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using posLead_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem PosLead.prod {ι : Type*} {s : Finset ι} {f : ι → ℤ[T;T⁻¹]}
    (h : ∀ i ∈ s, PosLead (f i)) : PosLead (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using posLead_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem PosLead.pow {p : ℤ[T;T⁻¹]} (hp : PosLead p) (n : ℕ) : PosLead (p ^ n) := by
  induction n with
  | zero => simpa using posLead_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hp

/-- A nonzero polynomial with positive leading coefficient and degree `≤ n` whose coefficient
of `v^n` does not vanish has degree exactly `n`. -/
theorem PosLead.top_of_coeff_ne_zero {p : ℤ[T;T⁻¹]} {n : ℤ} (hp : PosLead p) (hn : DegLE p n)
    (hne : p.coeff n ≠ 0) : Top p n := by
  rcases hp with rfl | ⟨d, hd⟩
  · simp at hne
  have hdn : d ≤ n := hd.le_of_degLE hn
  rcases eq_or_lt_of_le hdn with rfl | hlt
  · exact hd
  · exact absurd (hd.2 n hlt) hne

/-- **No cancellation** (Lemma 2.1 of the paper): if a sum of two polynomials with positive
leading coefficients has degree `≤ n`, so has each summand. -/
theorem PosLead.degLE_of_add {p q : ℤ[T;T⁻¹]} {n : ℤ} (hp : PosLead p) (hq : PosLead q)
    (h : DegLE (p + q) n) : DegLE p n := by
  rcases hp with rfl | ⟨d, hd⟩
  · exact degLE_zero n
  have hdn : d ≤ n := by
    rcases hq with rfl | ⟨e, he⟩
    · rw [add_zero] at h
      exact hd.le_of_degLE h
    · exact (le_max_left d e).trans ((hd.add he).le_of_degLE h)
  exact hd.2.mono hdn

theorem PosLead.degLE_of_add' {p q : ℤ[T;T⁻¹]} {n : ℤ} (hp : PosLead p) (hq : PosLead q)
    (h : DegLE (p + q) n) : DegLE q n := by
  rw [add_comm] at h
  exact hq.degLE_of_add hp h

/-- No cancellation in finite sums. -/
theorem PosLead.degLE_of_sum {ι : Type*} {s : Finset ι} {f : ι → ℤ[T;T⁻¹]} {n : ℤ}
    (hf : ∀ i ∈ s, PosLead (f i)) (h : DegLE (∑ i ∈ s, f i) n) {i : ι} (hi : i ∈ s) :
    DegLE (f i) n := by
  classical
  rw [← Finset.add_sum_erase s f hi] at h
  exact (hf i hi).degLE_of_add (PosLead.sum fun j hj => hf j (Finset.mem_of_mem_erase hj)) h

/-- If a sum of polynomials with positive leading coefficients has degree exactly `n`, then
some summand has degree exactly `n`. -/
theorem PosLead.exists_top_of_sum {ι : Type*} {s : Finset ι} {f : ι → ℤ[T;T⁻¹]} {n : ℤ}
    (hf : ∀ i ∈ s, PosLead (f i)) (h : Top (∑ i ∈ s, f i) n) : ∃ i ∈ s, Top (f i) n := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ i ∈ s, (f i).coeff n = 0 := fun i hi => by
    by_contra hne
    exact hcon i hi ((hf i hi).top_of_coeff_ne_zero (PosLead.degLE_of_sum hf h.2 hi) hne)
  have h1 := h.1
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_zero hz] at h1
  exact lt_irrefl _ h1

/-- If `p` has degree `d`, `q` has a positive leading coefficient or is zero, and `p q` has
degree `≤ n`, then `q` has degree `≤ n - d`. -/
theorem Top.degLE_of_mul {p q : ℤ[T;T⁻¹]} {d n : ℤ} (hp : Top p d) (hq : PosLead q)
    (h : DegLE (p * q) n) : DegLE q (n - d) := by
  rcases hq with rfl | ⟨e, he⟩
  · exact degLE_zero _
  have := (hp.mul he).le_of_degLE h
  exact he.2.mono (by omega)

/-- If `p q` has degree `n`, where `p` has degree `≤ a` and `q` is monic of degree `e` with
`a + e = n`, then `p` has degree `a`. -/
theorem Top.of_mul_monicDeg {p q : ℤ[T;T⁻¹]} {a e n : ℤ} (hpq : Top (p * q) n)
    (hp : DegLE p a) (hq : MonicDeg q e) (hn : a + e = n) : Top p a := by
  refine ⟨?_, hp⟩
  have h := hpq.1
  rw [← hn, coeff_mul_top hp hq.2, hq.1, mul_one] at h
  exact h

/-! ### The elements `ξ_s` -/

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `ξ_s = v^{L(s)} - v^{-L(s)}` is monic of degree `L(s)`. -/
theorem WeightFunction.monicDeg_xi (L : WeightFunction cs) (s : B) :
    MonicDeg (L.xi s) (L (cs.simple s) : ℤ) := by
  have ha : 0 < L (cs.simple s) := L.simple_pos s
  unfold WeightFunction.xi
  refine ⟨?_, fun k hk => ?_⟩
  · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply, ite_eq_left rfl, ite_eq_right (by omega), sub_zero]
  · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, LaurentPolynomial.T_apply,
      LaurentPolynomial.T_apply, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]

theorem WeightFunction.posLead_xi (L : WeightFunction cs) (s : B) : PosLead (L.xi s) :=
  (L.monicDeg_xi s).posLead

end LusztigBound
