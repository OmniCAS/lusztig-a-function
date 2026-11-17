/-
The expansion (1.2) of `T_x T_y` along a reduced word of `y`, and the resulting degree bound:
every monomial `v^n` of a structure constant `f_{x,y,z}` satisfies `n ≤ p * L_m` for some
deletion path from `x` to `z` with `p` stays (paper, §1.2).
-/
import LusztigBound.Defs.Hecke
import LusztigBound.Reduction.Path

namespace LusztigBound

open scoped LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]

theorem coeff_T_mul (a n : ℤ) (g : ℤ[T;T⁻¹]) :
    (LaurentPolynomial.T a * g).coeff n = g.coeff (n - a) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (n - a), one_mul]
  intro m' _
  constructor <;> intro h <;> omega

theorem coeff_one_ne_zero_iff (n : ℤ) : (1 : ℤ[T;T⁻¹]).coeff n ≠ 0 ↔ n = 0 := by
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
  constructor
  · intro h
    split_ifs at h with h0
    · exact h0.symm
    · exact absurd rfl h
  · rintro rfl
    simp

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-- `T_x T_s = T_{xs}` if `xs > x`. -/
theorem basis_mul_simple_of_not_isRightDescent {x : W} {i : B} (hd : ¬cs.IsRightDescent x i) :
    hb.basis x * hb.basis (cs.simple i) = hb.basis (x * cs.simple i) := by
  refine hb.basis_mul_basis _ _ ?_
  rw [cs.length_simple]
  exact cs.not_isRightDescent_iff.mp hd

/-- `T_x T_s = T_{xs} + ξ_s T_x` if `xs < x`. -/
theorem basis_mul_simple_of_isRightDescent {x : W} {i : B} (hd : cs.IsRightDescent x i) :
    hb.basis x * hb.basis (cs.simple i) = hb.basis (x * cs.simple i) + L.xi i • hb.basis x := by
  have hlen : cs.length (x * cs.simple i * cs.simple i) =
      cs.length (x * cs.simple i) + cs.length (cs.simple i) := by
    have := cs.isRightDescent_iff.mp hd
    rw [mul_assoc, cs.simple_mul_simple_self, mul_one, cs.length_simple]
    omega
  have hx : hb.basis x = hb.basis (x * cs.simple i) * hb.basis (cs.simple i) := by
    rw [hb.basis_mul_basis _ _ hlen, mul_assoc, cs.simple_mul_simple_self, mul_one]
  calc hb.basis x * hb.basis (cs.simple i)
      = hb.basis (x * cs.simple i) * (hb.basis (cs.simple i) * hb.basis (cs.simple i)) := by
        rw [← mul_assoc, ← hx]
    _ = hb.basis (x * cs.simple i) * (L.xi i • hb.basis (cs.simple i) + hb.basis 1) := by
        rw [hb.basis_simple_sq]
    _ = L.xi i • (hb.basis (x * cs.simple i) * hb.basis (cs.simple i)) +
          hb.basis (x * cs.simple i) * hb.basis 1 := by
        rw [mul_add, mul_smul_comm]
    _ = hb.basis (x * cs.simple i) + L.xi i • hb.basis x := by
        rw [← hx, hb.basis_mul_basis _ 1 (by simp), mul_one, add_comm]

/-- For a reduced word `i :: ω`, `T_{s_i π(ω)} = T_{s_i} T_{π(ω)}`. -/
theorem basis_wordProd_cons {i : B} {ω : List B} (h : cs.IsReduced (i :: ω)) :
    hb.basis (cs.wordProd (i :: ω)) = hb.basis (cs.simple i) * hb.basis (cs.wordProd ω) := by
  have hω : cs.IsReduced ω := by simpa using h.drop 1
  rw [cs.wordProd_cons, hb.basis_mul_basis]
  have h1 : cs.length (cs.wordProd (i :: ω)) = ω.length + 1 := h
  rw [cs.wordProd_cons] at h1
  rw [h1, cs.length_simple, hω]
  omega

/-- **Degree bound from the expansion (1.2).** Let `L_m` bound the weights of all simple
reflections. If `v^n` occurs in the coefficient of `T_z` in `T_x T_y`, where `y = π(ω)` for a
reduced word `ω`, then there is a deletion path from `x` to `z` along `ω` with `p` stays such
that `n ≤ p * L_m`. -/
theorem exists_path_of_coeff_ne_zero {Lm : ℕ} (hLm : ∀ i : B, L (cs.simple i) ≤ Lm) :
    ∀ ω : List B, cs.IsReduced ω → ∀ (x z : W) (n : ℤ),
      (hb.basis.repr (hb.basis x * hb.basis (cs.wordProd ω)) z).coeff n ≠ 0 →
        ∃ p : ℕ, Path cs x ω p z ∧ n ≤ ((p * Lm : ℕ) : ℤ) := by
  intro ω
  induction ω with
  | nil =>
    intro _ x z n hn
    rw [cs.wordProd_nil, hb.basis_mul_basis x 1 (by simp), mul_one, hb.basis.repr_self] at hn
    by_cases hxz : x = z
    · subst hxz
      rw [Finsupp.single_eq_same, coeff_one_ne_zero_iff] at hn
      exact ⟨0, Path.nil x, by simp [hn]⟩
    · rw [Finsupp.single_eq_of_ne (Ne.symm hxz)] at hn
      simp at hn
  | cons i ω ih =>
    intro hred x z n hn
    have hω : cs.IsReduced ω := by simpa using hred.drop 1
    rw [hb.basis_wordProd_cons hred, ← mul_assoc] at hn
    by_cases hd : cs.IsRightDescent x i
    swap
    · rw [hb.basis_mul_simple_of_not_isRightDescent hd] at hn
      obtain ⟨p, hp, hpn⟩ := ih hω _ z n hn
      exact ⟨p, Path.move hp, hpn⟩
    rw [hb.basis_mul_simple_of_isRightDescent hd] at hn
    · rw [add_mul, smul_mul_assoc, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hn
      by_cases h1 : (hb.basis.repr (hb.basis (x * cs.simple i) * hb.basis (cs.wordProd ω)) z).coeff n
          = 0
      · rw [h1, zero_add, WeightFunction.xi, sub_mul, AddMonoidAlgebra.coeff_sub,
          Finsupp.sub_apply, coeff_T_mul, coeff_T_mul] at hn
        set g := hb.basis.repr (hb.basis x * hb.basis (cs.wordProd ω)) z with hg
        have hL := hLm i
        by_cases h2 : g.coeff (n - (L (cs.simple i) : ℤ)) = 0
        · have h3 : g.coeff (n - -(L (cs.simple i) : ℤ)) ≠ 0 := by
            intro h3
            rw [h2, h3] at hn
            simp at hn
          obtain ⟨p, hp, hpn⟩ := ih hω x z _ h3
          refine ⟨p + 1, Path.stay hd hp, ?_⟩
          push_cast at hpn ⊢
          nlinarith
        · obtain ⟨p, hp, hpn⟩ := ih hω x z _ h2
          refine ⟨p + 1, Path.stay hd hp, ?_⟩
          push_cast at hpn ⊢
          have : (L (cs.simple i) : ℤ) ≤ Lm := by exact_mod_cast hL
          nlinarith
      · obtain ⟨p, hp, hpn⟩ := ih hω _ z n h1
        exact ⟨p, Path.move hp, hpn⟩

/-- If the number of stays of every deletion path along a reduced word is at most `K`, and
every simple reflection has weight at most `L_m`, then `K * L_m` is a bound. -/
theorem isBound_of_path_bound {K Lm : ℕ} (hLm : ∀ i : B, L (cs.simple i) ≤ Lm)
    (hK : ∀ (ω : List B) (x z : W) (p : ℕ), cs.IsReduced ω → Path cs x ω p z → p ≤ K) :
    hb.IsBound (K * Lm) := by
  intro x y z n hn
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced y
  obtain ⟨p, hp, hpn⟩ := hb.exists_path_of_coeff_ne_zero hLm ω hω x z n hn
  have := hK ω x z p hω hp
  refine hpn.trans ?_
  exact_mod_cast Nat.mul_le_mul_right Lm this

end HeckeBasis

end LusztigBound
