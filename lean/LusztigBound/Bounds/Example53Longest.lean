/-
Example 5.3 of the paper, second half: for the Coxeter group with Coxeter matrix `M53`,
`N(W) = 6`. Together with the intersecting set with `7` elements (`Bounds/Example53.lean`) this gives
`N'(W) > N(W)`.

The standard parabolic subgroups `W_I` (generators numbered `0, 1, 2, 3`, with
`m(0, 1) = 6`, `m(1, 2) = m(1, 3) = 3`):

* `I ⊇ {0, 1, 2}` or `I ⊇ {0, 1, 3}`: `W_I` is infinite (the subgroup on `{0, 1, 2}` is the
  affine group of type `G̃₂`; it fixes the vector `δ = √3 α₀ + 2 α₁ + α₂`, so it has no longest
  element);
* `I ⊆ {0, 1}`: dihedral, lengths `≤ 6`;
* `I ⊆ {1, 2, 3}`: type `A₃`, six positive roots, lengths `≤ 6`, and the longest element has
  length `6`;
* `I ⊆ {0, 2, 3}`: type `A₁³`, lengths `≤ 3`.
-/
import LusztigBound.Bounds.Example53
import LusztigBound.Bounds.Bounds

namespace LusztigBound

open CoxeterSystem Real

/-! ### The form and the reflections in coordinates -/

/-- `B(α_i, v) = ∑_j v_j B(α_i, α_j)`. -/
theorem bil_simpleRoot_eq_sum {B : Type*} [Fintype B] (M : CoxeterMatrix B) (i : B)
    (v : B →₀ ℝ) : bil M (simpleRoot i) v = ∑ j, v j * bil M (simpleRoot i) (simpleRoot j) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.add_apply]
    ring
  | single k a =>
    rw [Finset.sum_eq_single k]
    · rw [Finsupp.single_eq_same,
        show (Finsupp.single k a : B →₀ ℝ) = a • simpleRoot k by simp [simpleRoot],
        map_smul, smul_eq_mul]
    · intro j _ hjk
      simp [Ne.symm hjk]
    · intro h
      exact absurd (Finset.mem_univ k) h

theorem bil53_zero (v : Fin 4 →₀ ℝ) : bil M53 (simpleRoot 0) v = v 0 - √3 / 2 * v 1 := by
  rw [bil_simpleRoot_eq_sum, Fin.sum_univ_four, b53_0_0, b53_0_1, b53_0_2, b53_0_3]
  ring

theorem bil53_one (v : Fin 4 →₀ ℝ) :
    bil M53 (simpleRoot 1) v = -(√3 / 2) * v 0 + v 1 - 1 / 2 * v 2 - 1 / 2 * v 3 := by
  rw [bil_simpleRoot_eq_sum, Fin.sum_univ_four, b53_1_0, b53_1_1, b53_1_2, b53_1_3]
  ring

theorem bil53_two (v : Fin 4 →₀ ℝ) : bil M53 (simpleRoot 2) v = -(1 / 2) * v 1 + v 2 := by
  rw [bil_simpleRoot_eq_sum, Fin.sum_univ_four, b53_2_0, b53_2_1, b53_2_2, b53_2_3]
  ring

theorem bil53_three (v : Fin 4 →₀ ℝ) : bil M53 (simpleRoot 3) v = -(1 / 2) * v 1 + v 3 := by
  rw [bil_simpleRoot_eq_sum, Fin.sum_univ_four, b53_3_0, b53_3_1, b53_3_2, b53_3_3]
  ring

variable {W : Type*} [Group W] (cs : CoxeterSystem M53 W)

theorem rho53_zero (v : Fin 4 →₀ ℝ) :
    rho cs (cs.simple 0) v = v + (-2 * v 0 + √3 * v 1) • simpleRoot 0 := by
  rw [rho_simple, refl_apply, bil53_zero]
  module

theorem rho53_one (v : Fin 4 →₀ ℝ) :
    rho cs (cs.simple 1) v = v + (√3 * v 0 - 2 * v 1 + v 2 + v 3) • simpleRoot 1 := by
  rw [rho_simple, refl_apply, bil53_one]
  module

theorem rho53_two (v : Fin 4 →₀ ℝ) :
    rho cs (cs.simple 2) v = v + (v 1 - 2 * v 2) • simpleRoot 2 := by
  rw [rho_simple, refl_apply, bil53_two]
  module

theorem rho53_three (v : Fin 4 →₀ ℝ) :
    rho cs (cs.simple 3) v = v + (v 1 - 2 * v 3) • simpleRoot 3 := by
  rw [rho_simple, refl_apply, bil53_three]
  module

theorem simpleRoot_apply_eq_ite (j k : Fin 4) :
    (simpleRoot j : Fin 4 →₀ ℝ) k = if j = k then 1 else 0 := by
  rw [simpleRoot, Finsupp.single_apply]

/-! ### The parabolic subgroup on `{1, 2, 3}` (type `A₃`) -/

/-- The twelve roots of the parabolic subgroup on `{1, 2, 3}`, in coordinates. -/
def IsA3Root (v : Fin 4 →₀ ℝ) : Prop :=
  v 0 = 0 ∧
    ((v 1 = 1 ∧ v 2 = 0 ∧ v 3 = 0) ∨ (v 1 = 0 ∧ v 2 = 1 ∧ v 3 = 0) ∨
      (v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1) ∨ (v 1 = 1 ∧ v 2 = 1 ∧ v 3 = 0) ∨
      (v 1 = 1 ∧ v 2 = 0 ∧ v 3 = 1) ∨ (v 1 = 1 ∧ v 2 = 1 ∧ v 3 = 1) ∨
      (v 1 = -1 ∧ v 2 = 0 ∧ v 3 = 0) ∨ (v 1 = 0 ∧ v 2 = -1 ∧ v 3 = 0) ∨
      (v 1 = 0 ∧ v 2 = 0 ∧ v 3 = -1) ∨ (v 1 = -1 ∧ v 2 = -1 ∧ v 3 = 0) ∨
      (v 1 = -1 ∧ v 2 = 0 ∧ v 3 = -1) ∨ (v 1 = -1 ∧ v 2 = -1 ∧ v 3 = -1))

theorem isA3Root_rho_one {v : Fin 4 →₀ ℝ} (h : IsA3Root v) :
    IsA3Root (rho cs (cs.simple 1) v) := by
  obtain ⟨h0, h⟩ := h
  rw [rho53_one]
  refine ⟨by simp [simpleRoot_apply_eq_ite, h0], ?_⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ <;>
    norm_num [simpleRoot_apply_eq_ite, h0, h1, h2, h3]

theorem isA3Root_rho_two {v : Fin 4 →₀ ℝ} (h : IsA3Root v) :
    IsA3Root (rho cs (cs.simple 2) v) := by
  obtain ⟨h0, h⟩ := h
  rw [rho53_two]
  refine ⟨by simp [simpleRoot_apply_eq_ite, h0], ?_⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ <;>
    norm_num [simpleRoot_apply_eq_ite, h0, h1, h2, h3]

theorem isA3Root_rho_three {v : Fin 4 →₀ ℝ} (h : IsA3Root v) :
    IsA3Root (rho cs (cs.simple 3) v) := by
  obtain ⟨h0, h⟩ := h
  rw [rho53_three]
  refine ⟨by simp [simpleRoot_apply_eq_ite, h0], ?_⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ <;>
    norm_num [simpleRoot_apply_eq_ite, h0, h1, h2, h3]

/-- The six positive roots of the parabolic subgroup on `{1, 2, 3}`. -/
noncomputable def posA3 : Fin 6 → (Fin 4 →₀ ℝ) :=
  ![simpleRoot 1, simpleRoot 2, simpleRoot 3, simpleRoot 1 + simpleRoot 2,
    simpleRoot 1 + simpleRoot 3, simpleRoot 1 + simpleRoot 2 + simpleRoot 3]

theorem mem_range_posA3 {v : Fin 4 →₀ ℝ} (h : IsA3Root v) (hv : Nonneg v) :
    v ∈ Set.range posA3 := by
  obtain ⟨h0, h⟩ := h
  have e1 := hv 1
  have e2 := hv 2
  have e3 := hv 3
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩
  · exact ⟨0, by ext i; fin_cases i <;> simp [posA3, simpleRoot, h0, h1, h2, h3]⟩
  · exact ⟨1, by ext i; fin_cases i <;> simp [posA3, simpleRoot, h0, h1, h2, h3]⟩
  · exact ⟨2, by ext i; fin_cases i <;> simp [posA3, simpleRoot, h0, h1, h2, h3]⟩
  · exact ⟨3, by ext i; fin_cases i <;> simp [posA3, simpleRoot, h0, h1, h2, h3]⟩
  · exact ⟨4, by ext i; fin_cases i <;> simp [posA3, simpleRoot, h0, h1, h2, h3]⟩
  · exact ⟨5, by ext i; fin_cases i <;> simp [posA3, simpleRoot, h0, h1, h2, h3]⟩
  all_goals linarith

/-- Every element of the parabolic subgroup on `{1, 2, 3}` has length at most `6`. -/
theorem length_le_six_of_mem_parabolic_A3 {w : W}
    (hw : w ∈ parabolic cs ({1, 2, 3} : Set (Fin 4))) : cs.length w ≤ 6 := by
  have hsub : parabolicRoots cs ({1, 2, 3} : Set (Fin 4)) ⊆ {v | IsA3Root v} := by
    refine parabolicRoots_subset cs ?_ ?_
    · rintro i (rfl | rfl | rfl) <;>
        simp [IsA3Root, simpleRoot]
    · rintro i (rfl | rfl | rfl) v hv
      · exact isA3Root_rho_one cs hv
      · exact isA3Root_rho_two cs hv
      · exact isA3Root_rho_three cs hv
  exact length_le_of_parabolicRoots_subset cs posA3
    (fun γ hγ hpos => mem_range_posA3 (hsub hγ) hpos.nonneg) hw

/-! ### The parabolic subgroup on `{0, 2, 3}` (type `A₁³`) -/

/-- The six roots of the parabolic subgroup on `{0, 2, 3}`, in coordinates. -/
def IsA1Root (v : Fin 4 →₀ ℝ) : Prop :=
  v 1 = 0 ∧
    ((v 0 = 1 ∧ v 2 = 0 ∧ v 3 = 0) ∨ (v 0 = 0 ∧ v 2 = 1 ∧ v 3 = 0) ∨
      (v 0 = 0 ∧ v 2 = 0 ∧ v 3 = 1) ∨ (v 0 = -1 ∧ v 2 = 0 ∧ v 3 = 0) ∨
      (v 0 = 0 ∧ v 2 = -1 ∧ v 3 = 0) ∨ (v 0 = 0 ∧ v 2 = 0 ∧ v 3 = -1))

theorem isA1Root_rho_zero {v : Fin 4 →₀ ℝ} (h : IsA1Root v) :
    IsA1Root (rho cs (cs.simple 0) v) := by
  obtain ⟨h1, h⟩ := h
  rw [rho53_zero]
  refine ⟨by simp [simpleRoot_apply_eq_ite, h1], ?_⟩
  rcases h with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ |
    ⟨h0, h2, h3⟩ <;>
    norm_num [simpleRoot_apply_eq_ite, h0, h1, h2, h3]

theorem isA1Root_rho_two {v : Fin 4 →₀ ℝ} (h : IsA1Root v) :
    IsA1Root (rho cs (cs.simple 2) v) := by
  obtain ⟨h1, h⟩ := h
  rw [rho53_two]
  refine ⟨by simp [simpleRoot_apply_eq_ite, h1], ?_⟩
  rcases h with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ |
    ⟨h0, h2, h3⟩ <;>
    norm_num [simpleRoot_apply_eq_ite, h0, h1, h2, h3]

theorem isA1Root_rho_three {v : Fin 4 →₀ ℝ} (h : IsA1Root v) :
    IsA1Root (rho cs (cs.simple 3) v) := by
  obtain ⟨h1, h⟩ := h
  rw [rho53_three]
  refine ⟨by simp [simpleRoot_apply_eq_ite, h1], ?_⟩
  rcases h with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ |
    ⟨h0, h2, h3⟩ <;>
    norm_num [simpleRoot_apply_eq_ite, h0, h1, h2, h3]

/-- The three positive roots of the parabolic subgroup on `{0, 2, 3}`. -/
noncomputable def posA1 : Fin 3 → (Fin 4 →₀ ℝ) :=
  ![simpleRoot 0, simpleRoot 2, simpleRoot 3]

theorem mem_range_posA1 {v : Fin 4 →₀ ℝ} (h : IsA1Root v) (hv : Nonneg v) :
    v ∈ Set.range posA1 := by
  obtain ⟨h1, h⟩ := h
  have e0 := hv 0
  have e2 := hv 2
  have e3 := hv 3
  rcases h with ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ | ⟨h0, h2, h3⟩ |
    ⟨h0, h2, h3⟩
  · exact ⟨0, by ext i; fin_cases i <;> simp [posA1, simpleRoot, h0, h1, h2, h3]⟩
  · exact ⟨1, by ext i; fin_cases i <;> simp [posA1, simpleRoot, h0, h1, h2, h3]⟩
  · exact ⟨2, by ext i; fin_cases i <;> simp [posA1, simpleRoot, h0, h1, h2, h3]⟩
  all_goals linarith

/-- Every element of the parabolic subgroup on `{0, 2, 3}` has length at most `3`. -/
theorem length_le_three_of_mem_parabolic_A1 {w : W}
    (hw : w ∈ parabolic cs ({0, 2, 3} : Set (Fin 4))) : cs.length w ≤ 3 := by
  have hsub : parabolicRoots cs ({0, 2, 3} : Set (Fin 4)) ⊆ {v | IsA1Root v} := by
    refine parabolicRoots_subset cs ?_ ?_
    · rintro i (rfl | rfl | rfl) <;>
        simp [IsA1Root, simpleRoot]
    · rintro i (rfl | rfl | rfl) v hv
      · exact isA1Root_rho_zero cs hv
      · exact isA1Root_rho_two cs hv
      · exact isA1Root_rho_three cs hv
  exact length_le_of_parabolicRoots_subset cs posA1
    (fun γ hγ hpos => mem_range_posA1 (hsub hγ) hpos.nonneg) hw

/-! ### The infinite parabolic subgroups -/

theorem sqrt_three_mul_self : (√3 : ℝ) * √3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

/-- A standard parabolic subgroup `W_I` with `0, 1, k ∈ I`, `k = 2` or `3`, has no longest
element: `W_{0,1,k}` fixes `δ = √3 α₀ + 2 α₁ + α_k`, while a longest element would send it to
a vector with nonpositive coordinates. -/
theorem not_isLongest_of_mem {k : Fin 4} (hk : k = 2 ∨ k = 3) {w : W}
    (hw : IsLongest cs ({0, 1, k} : Set (Fin 4)) w) : False := by
  set δ : Fin 4 →₀ ℝ := (√3 : ℝ) • simpleRoot 0 + (2 : ℝ) • simpleRoot 1 + simpleRoot k with hδ
  have h3 := sqrt_three_mul_self
  have hfix : ∀ i ∈ ({0, 1, k} : Set (Fin 4)), rho cs (cs.simple i) δ = δ := by
    rintro i (rfl | rfl | rfl)
    · rw [rho53_zero]
      have hc : (-2 * δ 0 + √3 * δ 1 : ℝ) = 0 := by
        rcases hk with rfl | rfl <;>
          simp [hδ, simpleRoot] <;> ring
      rw [hc, zero_smul, add_zero]
    · rw [rho53_one]
      have hc : (√3 * δ 0 - 2 * δ 1 + δ 2 + δ 3 : ℝ) = 0 := by
        rcases hk with rfl | rfl <;>
          simp [hδ, simpleRoot] <;> linarith
      rw [hc, zero_smul, add_zero]
    · rcases hk with rfl | rfl
      · rw [rho53_two]
        have hc : (δ 1 - 2 * δ 2 : ℝ) = 0 := by
          simp [hδ, simpleRoot]
        rw [hc, zero_smul, add_zero]
      · rw [rho53_three]
        have hc : (δ 1 - 2 * δ 3 : ℝ) = 0 := by
          simp [hδ, simpleRoot]
        rw [hc, zero_smul, add_zero]
  have hwδ : rho cs w δ = δ := rho_eq_self_of_mem_parabolic cs hfix hw.1
  have hn : ∀ i ∈ ({0, 1, k} : Set (Fin 4)), Nonpos (rho cs w (simpleRoot i)) := fun i hi =>
    nonpos_rho_simpleRoot cs (hw.isRightDescent hi)
  have hnonpos : Nonpos (rho cs w δ) := by
    rw [hδ, map_add, map_add, map_smul, map_smul]
    exact (((hn 0 (by simp)).smul (Real.sqrt_nonneg 3)).add
      ((hn 1 (by simp)).smul (by norm_num))).add (hn k (by simp))
  have h1 := hnonpos 1
  rw [hwδ] at h1
  have hδ1 : δ 1 = 2 := by
    rcases hk with rfl | rfl <;> simp [hδ, simpleRoot]
  rw [hδ1] at h1
  linarith

/-- If `W_I` is finite, then `I` does not contain `{0, 1, 2}` or `{0, 1, 3}`. -/
theorem not_mem_of_finite {I : Set (Fin 4)} (hfin : (parabolic cs I : Set W).Finite)
    (h0 : 0 ∈ I) (h1 : 1 ∈ I) {k : Fin 4} (hk : k = 2 ∨ k = 3) : k ∉ I := by
  intro hkI
  have hsub : ({0, 1, k} : Set (Fin 4)) ⊆ I := by
    rintro i (rfl | rfl | rfl) <;> assumption
  obtain ⟨w, hw⟩ := exists_isLongest_of_finite cs (hfin.subset (parabolic_mono cs hsub))
  exact not_isLongest_of_mem cs hk hw

/-! ### `N(W) = 6` -/

theorem M53_zero_one : M53 0 1 = 6 := rfl

/-- In a finite standard parabolic subgroup of `W`, every element has length at most `6`. -/
theorem length_le_six_of_finite {I : Set (Fin 4)} (hfin : (parabolic cs I : Set W).Finite)
    {w : W} (hw : w ∈ parabolic cs I) : cs.length w ≤ 6 := by
  by_cases h0 : (0 : Fin 4) ∈ I
  · by_cases h1 : (1 : Fin 4) ∈ I
    · -- `I ⊆ {0, 1}`: dihedral
      have h2 := not_mem_of_finite cs hfin h0 h1 (Or.inl rfl)
      have h3 := not_mem_of_finite cs hfin h0 h1 (Or.inr rfl)
      have hsub : I ⊆ ({0, 1} : Set (Fin 4)) := by
        intro i hi
        fin_cases i
        · simp
        · simp
        · exact absurd hi h2
        · exact absurd hi h3
      have h := length_le_of_mem_parabolic_pair cs (i := 0) (j := 1)
        (by rw [M53_zero_one]; norm_num) (parabolic_mono cs hsub hw)
      rwa [M53_zero_one] at h
    · -- `I ⊆ {0, 2, 3}`
      have hsub : I ⊆ ({0, 2, 3} : Set (Fin 4)) := by
        intro i hi
        fin_cases i
        · simp
        · exact absurd hi h1
        · simp
        · simp
      have h := length_le_three_of_mem_parabolic_A1 cs (parabolic_mono cs hsub hw)
      omega
  · -- `I ⊆ {1, 2, 3}`
    have hsub : I ⊆ ({1, 2, 3} : Set (Fin 4)) := by
      intro i hi
      fin_cases i
      · exact absurd hi h0
      · simp
      · simp
      · simp
    exact length_le_six_of_mem_parabolic_A3 cs (parabolic_mono cs hsub hw)

include cs in
theorem roots53_injective : Function.Injective roots53 := by
  intro k l hkl
  by_contra hne
  have h1 := abs_bil_roots53_lt_one hne
  rw [hkl, (isPosRoot_roots53 cs l).isRoot.bil_self, abs_one] at h1
  exact lt_irrefl _ h1

/-- **Example 5.3:** `N(W) = 6`. The maximum is attained by the longest element of the
parabolic subgroup on `{1, 2, 3}` (the set `I = {s₂, s₃, s₄}` of the paper), of type `A₃`. -/
theorem nL_M53 : nL cs (WeightFunction.ofLength cs) = 6 := by
  have hle : ∀ n ∈ longestWeights cs (WeightFunction.ofLength cs), n ≤ 6 := by
    rintro n ⟨I, w, hfin, hw, rfl⟩
    exact length_le_six_of_finite cs hfin hw.1
  have hmem : 6 ∈ longestWeights cs (WeightFunction.ofLength cs) := by
    have hfin : (parabolic cs ({1, 2, 3} : Set (Fin 4)) : Set W).Finite :=
      (finite_setOf_length_le cs 6).subset fun w hw => length_le_six_of_mem_parabolic_A3 cs hw
    obtain ⟨w, hw⟩ := exists_isLongest_of_finite cs hfin
    refine ⟨{1, 2, 3}, w, hfin, hw, ?_⟩
    show cs.length w = 6
    refine le_antisymm (length_le_six_of_mem_parabolic_A3 cs hw.1) ?_
    -- the six positive roots supported on `{1, 2, 3}` are inversions of `w`
    have hn1 : Nonpos (rho cs w (simpleRoot 1)) :=
      nonpos_rho_simpleRoot cs (hw.isRightDescent (by simp))
    have hn2 : Nonpos (rho cs w (simpleRoot 2)) :=
      nonpos_rho_simpleRoot cs (hw.isRightDescent (by simp))
    have hn3 : Nonpos (rho cs w (simpleRoot 3)) :=
      nonpos_rho_simpleRoot cs (hw.isRightDescent (by simp))
    have hinv : ∀ k : Fin 6, IsInversion cs w (roots53 k.succ) := by
      intro k
      refine ⟨isPosRoot_roots53 cs _, ?_⟩
      show Nonpos (rho cs w (roots53 k.succ))
      fin_cases k
      · exact hn2
      · exact hn1
      · exact hn3
      · show Nonpos (rho cs w (simpleRoot 1 + simpleRoot 2))
        rw [map_add]
        exact hn1.add hn2
      · show Nonpos (rho cs w (simpleRoot 1 + simpleRoot 3))
        rw [map_add]
        exact hn1.add hn3
      · show Nonpos (rho cs w (simpleRoot 1 + simpleRoot 2 + simpleRoot 3))
        rw [map_add, map_add]
        exact (hn1.add hn2).add hn3
    have hinj : Function.Injective fun k : Fin 6 => roots53 k.succ :=
      (roots53_injective cs).comp (Fin.succ_injective 6)
    have hsub : Set.range (fun k : Fin 6 => roots53 k.succ) ⊆
        {γ : Fin 4 →₀ ℝ | IsInversion cs w γ} := by
      rintro _ ⟨k, rfl⟩
      exact hinv k
    have hcard := Set.ncard_le_ncard hsub (finite_setOf_isInversion cs w)
    rw [ncard_setOf_isInversion cs _ w rfl, ← Set.image_univ,
      Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin] at hcard
    exact hcard
  exact le_antisymm (hle _ (isGreatest_nL cs _).1) ((isGreatest_nL cs _).2 hmem)

/-- **Example 5.3:** `N'(W) > N(W)` for this group: there is an intersecting set with `7`
elements, while `N(W) = 6`. -/
theorem nL_lt_nPrime_M53 : nL cs (WeightFunction.ofLength cs) < nPrime cs := by
  obtain ⟨𝔔, h𝔔, hcard⟩ := exists_isIntersecting_encard_seven cs
  have h := encard_le_nPrime cs h𝔔
  rw [hcard] at h
  have h7 : 7 ≤ nPrime cs := by exact_mod_cast h
  rw [nL_M53]
  omega

end LusztigBound
