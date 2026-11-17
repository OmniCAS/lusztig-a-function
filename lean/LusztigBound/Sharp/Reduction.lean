/-
Reduction of Lusztig's sharp bound (Conjecture 1.1 of Chen–Hu; Theorem 1.1 of Q. Tang,
*Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210) to the structural statement of
Proposition 5.5 of Tang's paper.

Let `D` be the least bound (it exists by the theorem of Chen and Hu). Then

* `D` is attained: some `f_{x,y,z}` has degree `D` (paper, (2.4));
* some `f_{a,y,y}` has degree `D` (Lemma 2.2);
* choose such a `y` of minimal length. *If* `y = u w_J` with `W_J` finite, `u` length-additive on
  `W_J` and `u w_J u⁻¹` reduced (`MinimalStructure`: this is what Proposition 5.5 asserts),
  then `D ≤ L(w_J) ≤ N_L(W)` by the compression argument of §6 (`Compression.le`).

So `MinimalStructure` implies that `N_L(W)` is a bound. `MinimalStructure` itself is proved in
`LusztigBound/Sharp/Simple.lean` and `LusztigBound/Sharp/Main.lean`.
-/
import LusztigBound.Sharp.Compression

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u₁ v₁ w₁

variable {B : Type u₁} {W : Type v₁} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w₁} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-- If `p q` has degree `d + e`, where `p` and `q` have positive leading coefficients or are
zero and degrees `≤ d` and `≤ e`, then `p` has degree `d` and `q` has degree `e`. -/
theorem Top.of_mul {p q : ℤ[T;T⁻¹]} {d e : ℤ} (h : Top (p * q) (d + e)) (hp : PosLead p)
    (hq : PosLead q) (hpd : DegLE p d) (hqe : DegLE q e) : Top p d ∧ Top q e := by
  have hc := h.1
  rw [coeff_mul_top hpd hqe] at hc
  have h1 := hp.coeff_nonneg hpd
  have h2 := hq.coeff_nonneg hqe
  refine ⟨⟨?_, hpd⟩, ⟨?_, hqe⟩⟩
  · rcases eq_or_lt_of_le h1 with h0 | h0
    · rw [← h0, zero_mul] at hc
      exact absurd hc (lt_irrefl _)
    · exact h0
  · rcases eq_or_lt_of_le h2 with h0 | h0
    · rw [← h0, mul_zero] at hc
      exact absurd hc (lt_irrefl _)
    · exact h0

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

theorem IsBound.mono {hb : HeckeBasis cs L H} {m n : ℕ} (h : hb.IsBound m) (hmn : m ≤ n) :
    hb.IsBound n := fun x y z k hk => (h x y z k hk).trans (by exact_mod_cast hmn)

/-- `f_{e,e,e} = 1`. -/
theorem structConst_one : hb.structConst 1 1 1 = 1 := by
  unfold HeckeBasis.structConst
  rw [hb.basis_one, one_mul, ← hb.basis_one, hb.basis.repr_self, Finsupp.single_eq_same]

/-- The least bound is attained (paper, (2.4)): some `f_{x,y,z}` has degree `D`. -/
theorem exists_top_of_isLeast {D : ℕ} (hD : IsLeast {N | hb.IsBound N} D) :
    ∃ x y z : W, Top (hb.structConst x y z) D := by
  by_contra hcon
  push Not at hcon
  have hzero : ∀ x y z : W, (hb.structConst x y z).coeff (D : ℤ) = 0 := fun x y z => by
    by_contra hne
    exact hcon x y z ((hb.posLead_structConst x y z).top_of_coeff_ne_zero
      ((hb.isBound_iff_degLE D).mp hD.1 x y z) hne)
  rcases Nat.eq_zero_or_pos D with h0 | hpos
  · have h := hzero 1 1 1
    rw [hb.structConst_one, h0] at h
    exact one_ne_zero (coeff_one_zero' ▸ h)
  · have hb' : hb.IsBound (D - 1) := by
      intro x y z k hk
      have h1 := hD.1 x y z k hk
      have h2 : k ≠ (D : ℤ) := fun e => hk (e ▸ hzero x y z)
      have h3 : ((D - 1 : ℕ) : ℤ) = (D : ℤ) - 1 := by
        rw [Nat.cast_sub hpos]
        simp
      omega
    have := hD.2 hb'
    omega

/-- **Lemma 2.2.** If some `f_{x,y,z}` has degree `D` (a bound), then some `f_{a,y,y}` has
degree `D`: take the coefficient of `T_y` in `T_{x⁻¹}(T_x T_y) = (T_{x⁻¹} T_x) T_y`, i.e.
`∑_z f_{x,y,z}² = ∑_a f_{x⁻¹,x,a} f_{a,y,y}`. -/
theorem exists_top_diag {D : ℕ} (hD : hb.IsBound D) {x y z : W}
    (h : Top (hb.structConst x y z) D) : ∃ a : W, Top (hb.structConst a y y) D := by
  have hdeg := (hb.isBound_iff_degLE D).mp hD
  -- the two expansions of the coefficient of `T_y`
  have hl : hb.basis.repr (hb.basis x⁻¹ * (hb.basis x * hb.basis y)) y =
      ∑ z' ∈ (hb.basis.repr (hb.basis x * hb.basis y)).support,
        hb.structConst x y z' * hb.structConst x y z' := by
    rw [hb.repr_basis_mul]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [← hb.structConst_symm' x y z']
    rfl
  have hr : hb.basis.repr (hb.basis x⁻¹ * hb.basis x * hb.basis y) y =
      ∑ a ∈ (hb.basis.repr (hb.basis x⁻¹ * hb.basis x)).support,
        hb.structConst x⁻¹ x a * hb.structConst a y y := by
    rw [hb.repr_mul_basis]
    rfl
  -- the left side has degree `2 D`
  have hz : z ∈ (hb.basis.repr (hb.basis x * hb.basis y)).support := by
    rw [Finsupp.mem_support_iff]
    exact h.ne_zero
  have hltop : Top (∑ z' ∈ (hb.basis.repr (hb.basis x * hb.basis y)).support,
      hb.structConst x y z' * hb.structConst x y z') ((D : ℤ) + (D : ℤ)) :=
    PosLead.top_sum
      (fun z' _ => (hb.posLead_structConst x y z').mul (hb.posLead_structConst x y z'))
      (DegLE.sum fun z' _ => (hdeg x y z').mul (hdeg x y z')) hz (h.mul h)
  rw [← hl, ← mul_assoc, hr] at hltop
  obtain ⟨a, -, ha⟩ := PosLead.exists_top_of_sum
    (fun a _ => (hb.posLead_structConst x⁻¹ x a).mul (hb.posLead_structConst a y y)) hltop
  exact ⟨a, (ha.of_mul (hb.posLead_structConst _ _ _) (hb.posLead_structConst _ _ _)
    (hdeg _ _ _) (hdeg _ _ _)).2⟩

/-- **The structural statement** (Proposition 5.5 of the paper), for a bound `D`: if `f_{a,y,y}`
has degree `D` and `y` has minimal length among the elements with this property, then
`y = u w_J` for a finite standard parabolic subgroup `W_J` with longest element `w_J`, where `u`
is length-additive on `W_J` (it is the minimal representative of `u W_J`) and
`ℓ(u w_J u⁻¹) = 2 ℓ(u) + ℓ(w_J)`. -/
def MinimalStructure (D : ℕ) : Prop :=
  ∀ a y : W, Top (hb.structConst a y y) D →
    (∀ a' y' : W, Top (hb.structConst a' y' y') D → cs.length y ≤ cs.length y') →
    ∃ (J : Set B) (u w : W), (parabolic cs J : Set W).Finite ∧ IsLongest cs J w ∧
      (∀ k ∈ parabolic cs J, cs.length (u * k) = cs.length u + cs.length k) ∧
      y = u * w ∧ cs.length (u * w * u⁻¹) = 2 * cs.length u + cs.length w

/-- **§6 of the paper, with §2:** if the least bound `D` satisfies the structural statement of
Proposition 5.5, then `D ≤ N_L(W)`. -/
theorem le_nL_of_minimalStructure [Finite B] {D : ℕ} (hD : IsLeast {N | hb.IsBound N} D)
    (hS : hb.MinimalStructure D) : D ≤ nL cs L := by
  classical
  obtain ⟨x, y₀, z, h⟩ := hb.exists_top_of_isLeast hD
  obtain ⟨a₀, ha₀⟩ := hb.exists_top_diag hD.1 h
  -- choose `y` of minimal length
  have hex : ∃ n : ℕ, ∃ a y : W, Top (hb.structConst a y y) D ∧ cs.length y = n :=
    ⟨_, a₀, y₀, ha₀, rfl⟩
  obtain ⟨a, y, hay, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ a' y' : W, Top (hb.structConst a' y' y') D → cs.length y ≤ cs.length y' := by
    intro a' y' h'
    rw [hlen]
    exact Nat.find_min' hex ⟨a', y', h', rfl⟩
  obtain ⟨J, u, w, hfin, hw, hadd, rfl, hconj⟩ := hS a y hay hmin
  have c : hb.Compression D J u w a :=
    { bound := hD.1
      finite := hfin
      longest := hw
      additive := hadd
      conj := hconj
      top := hay
      minimal := hmin }
  have hmem : L w ∈ longestWeights cs L := ⟨J, w, hfin, hw, rfl⟩
  exact c.le.trans ((isGreatest_nL cs L).2 hmem)

/-- If the least bound satisfies the structural statement of Proposition 5.5, then `N_L(W)` is
a bound: Conjecture 1.1 holds for this Hecke algebra. -/
theorem isBound_nL_of_minimalStructure [Finite B]
    (hS : ∀ D : ℕ, IsLeast {N | hb.IsBound N} D → hb.MinimalStructure D) :
    hb.IsBound (nL cs L) := by
  classical
  obtain ⟨N, hN⟩ := exists_bound cs L
  have hex : ∃ n : ℕ, hb.IsBound n := ⟨N, hN H hb⟩
  have hD : IsLeast {n | hb.IsBound n} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun n hn => Nat.find_min' hex hn⟩
  exact (Nat.find_spec hex).mono (hb.le_nL_of_minimalStructure hD (hS _ hD))

/-- With the lower bound (every bound is `≥ N_L(W)`): under the structural statement, the least
bound is exactly `N_L(W)`, i.e. `max deg f_{x,y,z} = N_L(W)` (Theorem 1.1 of Tang's paper). -/
theorem isLeast_nL_of_minimalStructure [Finite B]
    (hS : ∀ D : ℕ, IsLeast {N | hb.IsBound N} D → hb.MinimalStructure D) :
    IsLeast {N | hb.IsBound N} (nL cs L) :=
  ⟨hb.isBound_nL_of_minimalStructure hS, fun _ hN => hb.nL_le_of_isBound hN⟩

end HeckeBasis

end LusztigBound
