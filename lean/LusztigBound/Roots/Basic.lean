/-
Roots of the geometric representation: invariance of the bilinear form, the fundamental
positivity theorem (`ℓ(w s) > ℓ(w)` implies `w α_s > 0`), and its first consequences
(paper, §2.1 and Lemma 2.2(3)).
-/
import LusztigBound.Defs.GeomRep

namespace LusztigBound

open Real CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Sign conditions on vectors of `V` -/

theorem Nonneg.add {v w : B →₀ ℝ} (hv : Nonneg v) (hw : Nonneg w) : Nonneg (v + w) :=
  fun i => by simpa using add_nonneg (hv i) (hw i)

theorem Nonneg.smul {v : B →₀ ℝ} {a : ℝ} (ha : 0 ≤ a) (hv : Nonneg v) : Nonneg (a • v) :=
  fun i => by simpa using mul_nonneg ha (hv i)

theorem Nonpos.add {v w : B →₀ ℝ} (hv : Nonpos v) (hw : Nonpos w) : Nonpos (v + w) :=
  fun i => by simpa using add_nonpos (hv i) (hw i)

theorem Nonpos.smul {v : B →₀ ℝ} {a : ℝ} (ha : 0 ≤ a) (hv : Nonpos v) : Nonpos (a • v) :=
  fun i => by simpa using mul_nonpos_of_nonneg_of_nonpos ha (hv i)

theorem Nonneg.neg {v : B →₀ ℝ} (hv : Nonneg v) : Nonpos (-v) :=
  fun i => by simpa using hv i

theorem Nonpos.neg {v : B →₀ ℝ} (hv : Nonpos v) : Nonneg (-v) :=
  fun i => by simpa using hv i

theorem nonpos_neg_iff {v : B →₀ ℝ} : Nonpos (-v) ↔ Nonneg v :=
  ⟨fun h i => by simpa using h i, Nonneg.neg⟩

theorem nonneg_neg_iff {v : B →₀ ℝ} : Nonneg (-v) ↔ Nonpos v :=
  ⟨fun h i => by simpa using h i, Nonpos.neg⟩

theorem nonneg_simpleRoot (i : B) : Nonneg (simpleRoot i) := fun j => by
  by_cases h : i = j
  · subst h; simp
  · simp [simpleRoot_apply_of_ne h]

theorem eq_zero_of_nonneg_of_nonpos {v : B →₀ ℝ} (h1 : Nonneg v) (h2 : Nonpos v) : v = 0 :=
  Finsupp.ext fun i => le_antisymm (h2 i) (h1 i)

/-! ### Basic properties of `rho` -/

@[simp] theorem rho_simple (i : B) : rho cs (cs.simple i) = refl M (simpleRoot i) :=
  cs.lift_apply_simple isLiftable_refl i

theorem rho_mul (w w' : W) (v : B →₀ ℝ) : rho cs (w * w') v = rho cs w (rho cs w' v) := by
  rw [map_mul, Module.End.mul_apply]

@[simp] theorem rho_one (v : B →₀ ℝ) : rho cs 1 v = v := by
  rw [map_one, Module.End.one_apply]

@[simp] theorem rho_inv_rho (w : W) (v : B →₀ ℝ) : rho cs w⁻¹ (rho cs w v) = v := by
  rw [← rho_mul, inv_mul_cancel, rho_one]

@[simp] theorem rho_rho_inv (w : W) (v : B →₀ ℝ) : rho cs w (rho cs w⁻¹ v) = v := by
  rw [← rho_mul, mul_inv_cancel, rho_one]

/-- The geometric representation preserves the bilinear form. -/
theorem bil_rho (w : W) : ∀ v v' : B →₀ ℝ, bil M (rho cs w v) (rho cs w v') = bil M v v' := by
  refine cs.simple_induction_left
    (p := fun w => ∀ v v' : B →₀ ℝ, bil M (rho cs w v) (rho cs w v') = bil M v v') w
    (fun v v' => by simp) (fun w i ih v v' => ?_)
  rw [rho_mul, rho_mul, rho_simple, bil_refl_refl (bil_simpleRoot_self M i), ih]

theorem bil_rho_left (w : W) (v v' : B →₀ ℝ) :
    bil M (rho cs w v) v' = bil M v (rho cs w⁻¹ v') := by
  conv_lhs => rw [← rho_rho_inv cs w v']
  rw [bil_rho]

theorem rho_simple_simpleRoot (i : B) : rho cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [rho_simple, refl_self (bil_simpleRoot_self M i)]

/-! ### The action of alternating words on a simple root -/

/-- The rank 2 computation: `(⋯ s_i s_j) α_i` (with `k` factors) in terms of `U_{k-1}(cos(π/m))`. -/
theorem rho_alternatingWord_simpleRoot (i j : B) (k : ℕ) :
    rho cs (cs.wordProd (alternatingWord i j k)) (simpleRoot i) =
      (if Even k then cheb (cos (π / (M i j : ℝ))) (k + 1) else cheb (cos (π / (M i j : ℝ))) k) •
          simpleRoot i +
        (if Even k then cheb (cos (π / (M i j : ℝ))) k else cheb (cos (π / (M i j : ℝ))) (k + 1)) •
          simpleRoot j := by
  have hγδ : bil M (simpleRoot i) (simpleRoot j) = -cos (π / (M i j : ℝ)) :=
    bil_simpleRoot_simpleRoot M i j
  induction k with
  | zero => simp [alternatingWord]
  | succ k ih =>
    rw [alternatingWord_succ', cs.wordProd_cons, rho_mul, ih, rho_simple]
    by_cases hk : Even k
    · have hk' : ¬Even (k + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [hk, hk', ↓reduceIte]
      rw [refl_right_combo (bil_simpleRoot_self M j) hγδ, cheb_add_two]
      module
    · have hk' : Even (k + 1) := by rwa [Nat.even_add_one]
      simp only [hk, hk', ↓reduceIte]
      rw [refl_left_combo (bil_simpleRoot_self M i) hγδ, cheb_add_two]
      module

theorem cheb_cos_pi_div_nonneg {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ m) :
    0 ≤ cheb (cos (π / m)) k := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθpos : 0 < π / m := div_pos pi_pos hm0
  have hθlt : π / m < π := by
    rw [div_lt_iff₀ hm0]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [pi_pos]
  have hsin : 0 < sin (π / m) := sin_pos_of_pos_of_lt_pi hθpos hθlt
  have h := cheb_cos_mul_sin (π / m) k
  have hk0 : 0 ≤ (k : ℝ) * (π / m) := by positivity
  have hkπ : (k : ℝ) * (π / m) ≤ π := by
    rw [← mul_div_assoc, div_le_iff₀ hm0]
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    nlinarith [pi_pos]
  have h2 : 0 ≤ cheb (cos (π / m)) k * sin (π / m) := by
    rw [h]
    exact sin_nonneg_of_nonneg_of_le_pi hk0 hkπ
  exact nonneg_of_mul_nonneg_left h2 hsin

/-- The coefficients in `rho_alternatingWord_simpleRoot` are nonnegative as long as the
alternating word is shorter than `m_{ij}`. -/
theorem cheb_coxeter_nonneg {i j : B} (hij : i ≠ j) {k : ℕ} (hk : M i j = 0 ∨ k ≤ M i j) :
    0 ≤ cheb (cos (π / (M i j : ℝ))) k := by
  by_cases h0 : M i j = 0
  · rw [h0]
    simp [cheb_one_eq]
  · have h1 : M i j ≠ 1 := M.off_diagonal i j hij
    exact cheb_cos_pi_div_nonneg (by omega) (hk.resolve_left h0)

/-! ### The positivity theorem -/

private theorem length_head_bound {u : W} {c : B} (ω : List B) (h : cs.IsRightDescent u c) :
    cs.length (u * cs.wordProd (c :: ω)) + 2 ≤ cs.length u + (ω.length + 1) := by
  have h1 := cs.isRightDescent_iff.mp h
  have h2 : u * cs.wordProd (c :: ω) = (u * cs.simple c) * cs.wordProd ω := by
    rw [cs.wordProd_cons, mul_assoc]
  have h3 := cs.length_mul_le (u * cs.simple c) (cs.wordProd ω)
  have h4 := cs.length_wordProd_le ω
  rw [h2]
  omega

private theorem length_concat_bound (u : W) (c : B) (ω : List B) :
    cs.length (u * cs.wordProd (ω.concat c) * cs.simple c) ≤ cs.length u + ω.length := by
  have h2 : u * cs.wordProd (ω.concat c) * cs.simple c = u * cs.wordProd ω := by
    rw [cs.wordProd_concat, mul_assoc, mul_assoc, cs.simple_mul_simple_self, mul_one]
  have h3 := cs.length_mul_le u (cs.wordProd ω)
  have h4 := cs.length_wordProd_le ω
  rw [h2]
  omega

/-- **Positivity theorem**, first half: if `ℓ(w s_i) > ℓ(w)`, then `w α_i` is a nonnegative
combination of simple roots. (Humphreys, *Reflection groups and Coxeter groups*, Theorem 5.4.) -/
theorem nonneg_rho_simpleRoot_aux : ∀ (n : ℕ) (w : W), cs.length w = n → ∀ i : B,
    ¬cs.IsRightDescent w i → Nonneg (rho cs w (simpleRoot i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw i hi
  by_cases hw1 : w = 1
  · subst hw1
    simpa using nonneg_simpleRoot i
  obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
  have hij : i ≠ j := by
    rintro rfl
    exact hi hj
  have hi' := cs.not_isRightDescent_iff.mp hi
  -- factorizations `w = u * (alternating word in i, j of length k)` with `ℓ(u) + k = ℓ(w)`
  let P : ℕ → Prop := fun k => ∃ (u : W) (a b : B), ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) ∧
    w = u * cs.wordProd (alternatingWord a b k) ∧ cs.length u + k = cs.length w
  have hP1 : P 1 := by
    refine ⟨w * cs.simple j, i, j, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · simp [alternatingWord]
    · have := cs.isRightDescent_iff.mp hj
      omega
  have hPle : ∀ k, P k → k ≤ cs.length w := by
    rintro k ⟨u, a, b, -, -, h⟩
    omega
  obtain ⟨k, hk, hmax⟩ : ∃ k, P k ∧ ∀ k', k < k' → ¬P k' := by
    classical
    refine ⟨Nat.findGreatest P (cs.length w), Nat.findGreatest_spec (hPle 1 hP1) hP1,
      fun k' hk' hP' => ?_⟩
    exact absurd (Nat.le_findGreatest (hPle k' hP') hP') (not_le.mpr hk')
  have hk1 : 1 ≤ k := by
    by_contra h
    exact hmax 1 (by omega) hP1
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
  obtain ⟨u, a, b, hab, hwu, hlen⟩ := hk
  -- the first letter of the alternating word is not a right descent of `u`
  have hfirst : ¬cs.IsRightDescent u (if Even k₀ then b else a) := by
    intro hd
    have h := length_head_bound cs (alternatingWord a b k₀) hd
    rw [← alternatingWord_succ', ← hwu, length_alternatingWord] at h
    omega
  -- neither is the other letter, by maximality of `k`
  have hsecond : ¬cs.IsRightDescent u (if Even (k₀ + 1) then b else a) := by
    intro hd
    refine hmax (k₀ + 1 + 1) (by omega) ⟨u * cs.simple (if Even (k₀ + 1) then b else a), a, b, hab,
      ?_, ?_⟩
    · rw [alternatingWord_succ' a b (k₀ + 1), cs.wordProd_cons, mul_assoc,
        cs.simple_mul_simple_cancel_left]
      exact hwu
    · have := cs.isRightDescent_iff.mp hd
      omega
  have hua : ¬cs.IsRightDescent u a ∧ ¬cs.IsRightDescent u b := by
    by_cases hk₀ : Even k₀
    · have hk₀' : ¬Even (k₀ + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [hk₀, hk₀', ↓reduceIte] at hfirst hsecond
      exact ⟨hsecond, hfirst⟩
    · have hk₀' : Even (k₀ + 1) := by rwa [Nat.even_add_one]
      simp only [hk₀, hk₀', ↓reduceIte] at hfirst hsecond
      exact ⟨hfirst, hsecond⟩
  -- the alternating word ends with `j`
  have hab' : a = i ∧ b = j := by
    rcases hab with h | ⟨ha, hb⟩
    · exact h
    · exfalso
      rw [ha, hb] at hwu
      have h := length_concat_bound cs u i (alternatingWord i j k₀)
      rw [← alternatingWord_succ, ← hwu, length_alternatingWord] at h
      omega
  obtain ⟨rfl, rfl⟩ := hab'
  -- the alternating word is shorter than `m_{ab}`
  have hkm : M a b = 0 ∨ k₀ + 1 < M a b := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hM0, hMle⟩ := hcon
    rcases Nat.lt_or_eq_of_le (not_lt.mp hMle) with hlt | heq
    · have hnr := cs.not_isReduced_alternatingWord a b hM0 hlt
      have h1 : cs.length (cs.wordProd (alternatingWord a b (k₀ + 1))) ≠ k₀ + 1 := by
        intro h
        apply hnr
        show cs.length (cs.wordProd (alternatingWord a b (k₀ + 1))) =
          (alternatingWord a b (k₀ + 1)).length
        rw [h, length_alternatingWord]
      have h2 := cs.length_wordProd_le (alternatingWord a b (k₀ + 1))
      rw [length_alternatingWord] at h2
      have h3 := cs.length_mul_le u (cs.wordProd (alternatingWord a b (k₀ + 1)))
      rw [← hwu] at h3
      omega
    · have h1 := cs.prod_alternatingWord_eq_prod_alternatingWord_sub a b (k₀ + 1) (by omega)
      have h2 : M a b * 2 - (k₀ + 1) = k₀ + 1 := by omega
      rw [h2] at h1
      have h := length_concat_bound cs u a (alternatingWord a b k₀)
      rw [← alternatingWord_succ, ← h1, ← hwu, length_alternatingWord] at h
      omega
  -- conclude from the induction hypothesis for `u` and the rank 2 computation
  have hu : cs.length u < n := by omega
  have hua' := ih (cs.length u) hu u rfl a hua.1
  have hub' := ih (cs.length u) hu u rfl b hua.2
  rw [hwu, rho_mul, rho_alternatingWord_simpleRoot, map_add, map_smul, map_smul]
  have hc0 : 0 ≤ cheb (cos (π / (M a b : ℝ))) (k₀ + 1) :=
    cheb_coxeter_nonneg hij (by omega)
  have hc1 : 0 ≤ cheb (cos (π / (M a b : ℝ))) (k₀ + 1 + 1) :=
    cheb_coxeter_nonneg hij (by omega)
  refine Nonneg.add (Nonneg.smul ?_ hua') (Nonneg.smul ?_ hub') <;> split_ifs <;> assumption

/-- **Positivity theorem**: if `ℓ(w s_i) > ℓ(w)`, then `w α_i ≥ 0`. -/
theorem nonneg_rho_simpleRoot {w : W} {i : B} (h : ¬cs.IsRightDescent w i) :
    Nonneg (rho cs w (simpleRoot i)) :=
  nonneg_rho_simpleRoot_aux cs _ w rfl i h

/-- **Positivity theorem**: if `ℓ(w s_i) < ℓ(w)`, then `w α_i ≤ 0`. -/
theorem nonpos_rho_simpleRoot {w : W} {i : B} (h : cs.IsRightDescent w i) :
    Nonpos (rho cs w (simpleRoot i)) := by
  have h1 : ¬cs.IsRightDescent (w * cs.simple i) i := by
    rw [cs.isRightDescent_iff_not_isRightDescent_mul] at h
    exact h
  have h2 := nonneg_rho_simpleRoot cs h1
  rw [rho_mul, rho_simple_simpleRoot, map_neg] at h2
  exact nonneg_neg_iff.mp h2

end LusztigBound
