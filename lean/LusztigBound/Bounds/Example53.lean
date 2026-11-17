/-
Example 5.3 of the paper: for the Coxeter group with Coxeter matrix `M53` the seven hyperplanes
`H_{α₁}, H_{β₁}, …, H_{β₆}` form an intersecting set, where `β₁, …, β₆` are the positive roots of
the parabolic subgroup `W_I`, `I = {s₂, s₃, s₄}` (of type `A₃`).

In the paper this is compared with `N(W) = ℓ(w_I) = 6`; the computation of `N(W)` is not
formalized here.
-/
import LusztigBound.Defs.Example53
import LusztigBound.Geometry.Intersecting

namespace LusztigBound

open CoxeterSystem Real

/-- The values `B(α_i, α_j)` for the Coxeter matrix `M53`. -/
theorem bil_M53 (i j : Fin 4) :
    bil M53 (simpleRoot i) (simpleRoot j) =
      (!![1, -(√3 / 2), 0, 0; -(√3 / 2), 1, -(1 / 2), -(1 / 2); 0, -(1 / 2), 1, 0;
        0, -(1 / 2), 0, 1] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  rw [bil_simpleRoot_simpleRoot]
  fin_cases i <;> fin_cases j <;>
    simp [M53, Real.cos_pi_div_two, Real.cos_pi_div_three, Real.cos_pi_div_six]

theorem b53_0_0 : bil M53 (simpleRoot 0) (simpleRoot 0) = 1 := by
  rw [bil_M53]
  rfl

theorem b53_0_1 : bil M53 (simpleRoot 0) (simpleRoot 1) = -(√3 / 2) := by
  rw [bil_M53]
  rfl

theorem b53_0_2 : bil M53 (simpleRoot 0) (simpleRoot 2) = 0 := by
  rw [bil_M53]
  rfl

theorem b53_0_3 : bil M53 (simpleRoot 0) (simpleRoot 3) = 0 := by
  rw [bil_M53]
  rfl

theorem b53_1_0 : bil M53 (simpleRoot 1) (simpleRoot 0) = -(√3 / 2) := by
  rw [bil_M53]
  rfl

theorem b53_1_1 : bil M53 (simpleRoot 1) (simpleRoot 1) = 1 := by
  rw [bil_M53]
  rfl

theorem b53_1_2 : bil M53 (simpleRoot 1) (simpleRoot 2) = -(1 / 2) := by
  rw [bil_M53]
  rfl

theorem b53_1_3 : bil M53 (simpleRoot 1) (simpleRoot 3) = -(1 / 2) := by
  rw [bil_M53]
  rfl

theorem b53_2_0 : bil M53 (simpleRoot 2) (simpleRoot 0) = 0 := by
  rw [bil_M53]
  rfl

theorem b53_2_1 : bil M53 (simpleRoot 2) (simpleRoot 1) = -(1 / 2) := by
  rw [bil_M53]
  rfl

theorem b53_2_2 : bil M53 (simpleRoot 2) (simpleRoot 2) = 1 := by
  rw [bil_M53]
  rfl

theorem b53_2_3 : bil M53 (simpleRoot 2) (simpleRoot 3) = 0 := by
  rw [bil_M53]
  rfl

theorem b53_3_0 : bil M53 (simpleRoot 3) (simpleRoot 0) = 0 := by
  rw [bil_M53]
  rfl

theorem b53_3_1 : bil M53 (simpleRoot 3) (simpleRoot 1) = -(1 / 2) := by
  rw [bil_M53]
  rfl

theorem b53_3_2 : bil M53 (simpleRoot 3) (simpleRoot 2) = 0 := by
  rw [bil_M53]
  rfl

theorem b53_3_3 : bil M53 (simpleRoot 3) (simpleRoot 3) = 1 := by
  rw [bil_M53]
  rfl

/-- The seven roots `α₁, β₁ = α₃, β₂ = α₂, β₃ = α₄, β₄ = α₃ + α₂, β₅ = α₂ + α₄,
β₆ = α₃ + α₂ + α₄` of Example 5.3 (simple roots numbered `0, 1, 2, 3`). -/
noncomputable def roots53 : Fin 7 → (Fin 4 →₀ ℝ) :=
  ![simpleRoot 0, simpleRoot 2, simpleRoot 1, simpleRoot 3, simpleRoot 1 + simpleRoot 2,
    simpleRoot 1 + simpleRoot 3, simpleRoot 1 + simpleRoot 2 + simpleRoot 3]

variable {W : Type*} [Group W] (cs : CoxeterSystem M53 W)

theorem rho53_two_one :
    rho cs (cs.simple 2) (simpleRoot 1) = simpleRoot 1 + simpleRoot 2 := by
  rw [rho_simple, refl_apply, b53_2_1, show (2 : ℝ) * -(1 / 2) = -1 by norm_num, neg_one_smul,
    sub_neg_eq_add]

theorem rho53_three_one :
    rho cs (cs.simple 3) (simpleRoot 1) = simpleRoot 1 + simpleRoot 3 := by
  rw [rho_simple, refl_apply, b53_3_1, show (2 : ℝ) * -(1 / 2) = -1 by norm_num, neg_one_smul,
    sub_neg_eq_add]

theorem rho53_three_two : rho cs (cs.simple 3) (simpleRoot 2) = simpleRoot 2 := by
  rw [rho_simple]
  exact refl_eq_self_of_bil_eq_zero b53_3_2

/-- The seven vectors are positive roots. -/
theorem isPosRoot_roots53 (k : Fin 7) : IsPosRoot cs (roots53 k) := by
  have h4 : IsPosRoot cs (simpleRoot 1 + simpleRoot 2 : Fin 4 →₀ ℝ) :=
    ⟨⟨cs.simple 2, 1, (rho53_two_one cs).symm⟩,
      (nonneg_simpleRoot 1).add (nonneg_simpleRoot 2)⟩
  have h5 : IsPosRoot cs (simpleRoot 1 + simpleRoot 3 : Fin 4 →₀ ℝ) :=
    ⟨⟨cs.simple 3, 1, (rho53_three_one cs).symm⟩,
      (nonneg_simpleRoot 1).add (nonneg_simpleRoot 3)⟩
  have h6 : IsPosRoot cs (simpleRoot 1 + simpleRoot 2 + simpleRoot 3 : Fin 4 →₀ ℝ) := by
    refine ⟨⟨cs.simple 3 * cs.simple 2, 1, ?_⟩,
      ((nonneg_simpleRoot 1).add (nonneg_simpleRoot 2)).add (nonneg_simpleRoot 3)⟩
    rw [rho_mul, rho53_two_one, map_add, rho53_three_one, rho53_three_two]
    abel
  fin_cases k
  · exact isPosRoot_simpleRoot cs 0
  · exact isPosRoot_simpleRoot cs 2
  · exact isPosRoot_simpleRoot cs 1
  · exact isPosRoot_simpleRoot cs 3
  · exact h4
  · exact h5
  · exact h6

theorem abs_lt_one_of_cases {x : ℝ}
    (hx : x = 0 ∨ x = 1 / 2 ∨ x = -(1 / 2) ∨ x = -(√3 / 2)) : |x| < 1 := by
  have h3 : (√3 : ℝ) < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3' : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  rw [abs_lt]
  rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith

/-- `|B(γ, δ)| < 1` for any two different roots among the seven: `B(α₁, β_i) ∈ {0, -√3/2}` and
`B(β_i, β_j) ∈ {0, ±1/2}`. -/
theorem abs_bil_roots53_lt_one {k l : Fin 7} (h : k ≠ l) :
    |bil M53 (roots53 k) (roots53 l)| < 1 := by
  apply abs_lt_one_of_cases
  fin_cases k <;> fin_cases l <;> first
    | exact absurd rfl h
    | norm_num [roots53, b53_0_0, b53_0_1, b53_0_2, b53_0_3, b53_1_0, b53_1_1, b53_1_2, b53_1_3, b53_2_0, b53_2_1, b53_2_2, b53_2_3, b53_3_0, b53_3_1, b53_3_2, b53_3_3]

/-- **Example 5.3.** For the Coxeter group with Coxeter matrix `M53` there is an intersecting set
with `7` elements: `{H_{α₁}, H_{β₁}, …, H_{β₆}}`. -/
theorem exists_isIntersecting_encard_seven :
    ∃ 𝔔 : Set (Set (Module.Dual ℝ (Fin 4 →₀ ℝ))), IsIntersecting cs 𝔔 ∧ 𝔔.encard = 7 := by
  have hne : ∀ k l : Fin 7, k ≠ l → roots53 k ≠ roots53 l := by
    intro k l hkl heq
    have h1 := abs_bil_roots53_lt_one hkl
    rw [heq, (isPosRoot_roots53 cs l).isRoot.bil_self, abs_one] at h1
    exact lt_irrefl _ h1
  have hinj : Function.Injective fun k : Fin 7 => hyperplane (roots53 k) := by
    intro k l hkl
    by_contra hne'
    exact hne k l hne' (eq_of_hyperplane_eq cs (isPosRoot_roots53 cs k) (isPosRoot_roots53 cs l)
      hkl)
  refine ⟨Set.range fun k : Fin 7 => hyperplane (roots53 k), ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨roots53 k, isPosRoot_roots53 cs k, rfl⟩
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    by_cases hkl : k = l
    · subst hkl
      obtain ⟨f, hf1, hf2⟩ :=
        hyperplane_inter_titsConeInterior_nonempty cs (isPosRoot_roots53 cs k).isRoot
      exact ⟨f, ⟨hf1, hf1⟩, hf2⟩
    · exact (hyperplane_inter_nonempty_iff cs (isPosRoot_roots53 cs k) (isPosRoot_roots53 cs l)
        (hne k l hkl)).mpr (abs_bil_roots53_lt_one hkl)
  · rw [← Set.image_univ, hinj.encard_image, Set.encard_univ]
    simp

end LusztigBound
