/-
The geometric (Tits) representation of a Coxeter system (paper, §2.1): the space `V` with basis
the simple roots, the canonical bilinear form `B`, the reflections, and the root system.
-/
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace LusztigBound

open Real

variable {B : Type*} (M : CoxeterMatrix B)

/-! ### The space `V`, simple roots and the bilinear form -/

/-- The simple root `α_i`, a basis vector of `V = B →₀ ℝ`. -/
noncomputable def simpleRoot (i : B) : B →₀ ℝ := Finsupp.single i 1

@[simp] theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := by
  simp [simpleRoot]

theorem simpleRoot_apply_of_ne {i j : B} (h : i ≠ j) : simpleRoot i j = 0 := by
  simp [simpleRoot, Finsupp.single_eq_of_ne' h]

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v i) h
  simp at this

/-- The canonical bilinear form on `V`: `B(α_i, α_j) = -cos (π / m_{ij})`, where `m_{ij} = 0`
encodes `m_{ij} = ∞` (then the value is `-cos 0 = -1`). -/
noncomputable def bil : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lift ((B →₀ ℝ) →ₗ[ℝ] ℝ) ℝ B fun i =>
    Finsupp.lift ℝ ℝ B fun j => -cos (π / (M i j : ℝ))

theorem bil_single_single (i j : B) (a b : ℝ) :
    bil M (Finsupp.single i a) (Finsupp.single j b) = a * b * -cos (π / (M i j : ℝ)) := by
  simp [bil]
  ring

theorem bil_simpleRoot_simpleRoot (i j : B) :
    bil M (simpleRoot i) (simpleRoot j) = -cos (π / (M i j : ℝ)) := by
  simp [simpleRoot, bil_single_single]

@[simp] theorem bil_simpleRoot_self (i : B) : bil M (simpleRoot i) (simpleRoot i) = 1 := by
  simp [bil_simpleRoot_simpleRoot]

theorem bil_comm (v w : B →₀ ℝ) : bil M v w = bil M w v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single i a =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single j b => rw [bil_single_single, bil_single_single, M.symmetric i j]; ring

/-- `B(v, α_i)` in coordinates. -/
theorem bil_apply_simpleRoot (v : B →₀ ℝ) (i : B) :
    bil M v (simpleRoot i) = v.sum fun j a => a * -cos (π / (M j i : ℝ)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply, hf, hg, Finsupp.sum_add_index'] <;> intros <;> ring
  | single j a => rw [simpleRoot, bil_single_single]; simp

/-! ### Reflections -/

/-- The reflection `v ↦ v - 2 B(γ, v) γ` along a vector `γ`. -/
noncomputable def refl (γ : B →₀ ℝ) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id - (2 : ℝ) • (bil M γ).smulRight γ

theorem refl_apply (γ v : B →₀ ℝ) : refl M γ v = v - (2 * bil M γ v) • γ := by
  simp [refl, mul_smul]

variable {M}

theorem refl_self {γ : B →₀ ℝ} (hγ : bil M γ γ = 1) : refl M γ γ = -γ := by
  rw [refl_apply, hγ]
  module

theorem bil_refl_left (γ v w : B →₀ ℝ) :
    bil M (refl M γ v) w = bil M v w - 2 * bil M γ v * bil M γ w := by
  simp [refl_apply]

theorem bil_refl_refl {γ : B →₀ ℝ} (hγ : bil M γ γ = 1) (v w : B →₀ ℝ) :
    bil M (refl M γ v) (refl M γ w) = bil M v w := by
  simp only [refl_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hγ]
  rw [bil_comm M v γ]
  ring

theorem refl_refl {γ : B →₀ ℝ} (hγ : bil M γ γ = 1) (v : B →₀ ℝ) :
    refl M γ (refl M γ v) = v := by
  simp only [refl_apply, map_sub, map_smul, hγ]
  module

theorem refl_mul_refl_self {γ : B →₀ ℝ} (hγ : bil M γ γ = 1) : refl M γ * refl M γ = 1 :=
  LinearMap.ext fun v => refl_refl hγ v

/-- A vector `B`-orthogonal to `γ` is fixed by the reflection along `γ`. -/
theorem refl_eq_self_of_bil_eq_zero {γ v : B →₀ ℝ} (h : bil M γ v = 0) : refl M γ v = v := by
  simp [refl_apply, h]

/-- `σ_γ (x γ + y δ) = (-x + 2 τ y) γ + y δ` when `B(γ, δ) = -τ`. -/
theorem refl_left_combo {γ δ : B →₀ ℝ} {τ : ℝ} (hγ : bil M γ γ = 1) (hγδ : bil M γ δ = -τ)
    (x y : ℝ) : refl M γ (x • γ + y • δ) = (-x + 2 * τ * y) • γ + y • δ := by
  simp only [refl_apply, map_add, map_smul, hγ, hγδ]
  module

/-- `σ_δ (x γ + y δ) = x γ + (-y + 2 τ x) δ` when `B(γ, δ) = -τ`. -/
theorem refl_right_combo {γ δ : B →₀ ℝ} {τ : ℝ} (hδ : bil M δ δ = 1) (hγδ : bil M γ δ = -τ)
    (x y : ℝ) : refl M δ (x • γ + y • δ) = x • γ + (-y + 2 * τ * x) • δ := by
  have hδγ : bil M δ γ = -τ := by rw [bil_comm, hγδ]
  simp only [refl_apply, map_add, map_smul, hδ, hδγ]
  module

/-! ### The sequence `U_{k-1}(t)` -/

/-- `cheb t k = U_{k-1}(t)` (Chebyshev polynomials of the second kind): the sequence
`0, 1, 2t, 4t² - 1, …` with `c_{k+2} = 2 t c_{k+1} - c_k`. For `t = cos θ` it is
`sin (k θ) / sin θ`, and for `t = 1` it is `k`. -/
noncomputable def cheb (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (k + 2) => 2 * t * cheb t (k + 1) - cheb t k

@[simp] theorem cheb_zero (t : ℝ) : cheb t 0 = 0 := by rw [cheb]

@[simp] theorem cheb_one (t : ℝ) : cheb t 1 = 1 := by rw [cheb]

theorem cheb_add_two (t : ℝ) (k : ℕ) : cheb t (k + 2) = 2 * t * cheb t (k + 1) - cheb t k := by
  rw [cheb]

theorem cheb_cos_mul_sin (θ : ℝ) : ∀ k : ℕ, cheb (cos θ) k * sin θ = sin (k * θ)
  | 0 => by simp
  | 1 => by simp
  | (k + 2) => by
    have h1 := cheb_cos_mul_sin θ (k + 1)
    have h0 := cheb_cos_mul_sin θ k
    have e1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have e0 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [cheb_add_two, sub_mul, mul_assoc, h1, h0, e1, e0, sin_add, sin_sub]
    ring

theorem cheb_one_eq (k : ℕ) : cheb 1 k = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k h0 h1 => rw [cheb_add_two, h1, h0]; push_cast; ring

/-! ### Powers of a product of two reflections -/

section TwoReflections

variable {γ δ : B →₀ ℝ} {τ : ℝ}

theorem refl_mul_refl_combo (hγ : bil M γ γ = 1) (hδ : bil M δ δ = 1) (hγδ : bil M γ δ = -τ)
    (x y : ℝ) :
    (refl M γ * refl M δ) (x • γ + y • δ) =
      (-x + 2 * τ * (-y + 2 * τ * x)) • γ + (-y + 2 * τ * x) • δ := by
  rw [Module.End.mul_apply, refl_right_combo hδ hγδ, refl_left_combo hγ hγδ]

theorem refl_mul_refl_pow_left (hγ : bil M γ γ = 1) (hδ : bil M δ δ = 1)
    (hγδ : bil M γ δ = -τ) (n : ℕ) :
    ((refl M γ * refl M δ) ^ n) γ = cheb τ (2 * n + 1) • γ + cheb τ (2 * n) • δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, refl_mul_refl_combo hγ hδ hγδ]
    have e1 : cheb τ (2 * (n + 1)) = 2 * τ * cheb τ (2 * n + 1) - cheb τ (2 * n) :=
      cheb_add_two τ (2 * n)
    have e2 : cheb τ (2 * (n + 1) + 1) = 2 * τ * cheb τ (2 * (n + 1)) - cheb τ (2 * n + 1) :=
      cheb_add_two τ (2 * n + 1)
    rw [e2, e1]
    module

theorem refl_mul_refl_pow_right (hγ : bil M γ γ = 1) (hδ : bil M δ δ = 1)
    (hγδ : bil M γ δ = -τ) (n : ℕ) :
    ((refl M γ * refl M δ) ^ (n + 1)) δ =
      (-cheb τ (2 * n + 2)) • γ + (-cheb τ (2 * n + 1)) • δ := by
  induction n with
  | zero =>
    have e2 : cheb τ (2 * 0 + 2) = 2 * τ := by
      rw [show 2 * 0 + 2 = 0 + 2 from rfl, cheb_add_two]
      simp
    have e1 : cheb τ (2 * 0 + 1) = 1 := cheb_one τ
    rw [pow_one, Module.End.mul_apply, refl_self hδ, map_neg, refl_apply, hγδ, e2, e1]
    module
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, refl_mul_refl_combo hγ hδ hγδ]
    have e1 : cheb τ (2 * (n + 1) + 1) = 2 * τ * cheb τ (2 * n + 2) - cheb τ (2 * n + 1) :=
      cheb_add_two τ (2 * n + 1)
    have e2 : cheb τ (2 * (n + 1) + 2) = 2 * τ * cheb τ (2 * (n + 1) + 1) - cheb τ (2 * n + 2) :=
      cheb_add_two τ (2 * n + 2)
    rw [e2, e1]
    module

/-- If `B(γ, δ) = -cos (π / m)` with `m ≥ 2`, then `(σ_γ σ_δ)^m = 1`. -/
theorem refl_mul_refl_pow_eq_one {m : ℕ} (hm : 2 ≤ m) (hγ : bil M γ γ = 1) (hδ : bil M δ δ = 1)
    (hγδ : bil M γ δ = -cos (π / m)) : (refl M γ * refl M δ) ^ m = 1 := by
  set θ : ℝ := π / m with hθ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθpos : 0 < θ := div_pos pi_pos hm0
  have hθlt : θ < π := by
    rw [hθ, div_lt_iff₀ hm0]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [pi_pos]
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hmθ : (m : ℝ) * θ = π := by rw [hθ]; field_simp
  -- the values of `cheb` at `2m - 1`, `2m`, `2m + 1`
  have c0 : cheb (cos θ) (2 * m) = 0 := by
    have h := cheb_cos_mul_sin θ (2 * m)
    have e : ((2 * m : ℕ) : ℝ) * θ = 2 * π := by push_cast; rw [mul_assoc, hmθ]
    rw [e, sin_two_pi] at h
    exact (mul_eq_zero.mp h).resolve_right hsin.ne'
  have c1 : cheb (cos θ) (2 * m + 1) = 1 := by
    have h := cheb_cos_mul_sin θ (2 * m + 1)
    have e : ((2 * m + 1 : ℕ) : ℝ) * θ = θ + 2 * π := by push_cast; rw [add_mul, mul_assoc, hmθ]; ring
    rw [e, sin_add_two_pi] at h
    exact mul_right_cancel₀ hsin.ne' (by rw [h, one_mul])
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have c2 : cheb (cos θ) (2 * n + 1) = -1 := by
    have h := cheb_cos_mul_sin θ (2 * n + 1)
    have e : ((2 * n + 1 : ℕ) : ℝ) * θ = 2 * π - θ := by
      have : ((n + 1 : ℕ) : ℝ) * θ = π := hmθ
      push_cast at this ⊢
      linarith
    rw [e, sin_two_pi_sub] at h
    exact mul_right_cancel₀ hsin.ne' (by rw [h]; ring)
  have hτ : 1 - cos θ ^ 2 ≠ 0 := by
    have : 1 - cos θ ^ 2 = sin θ ^ 2 := by rw [← sin_sq_add_cos_sq θ]; ring
    rw [this]
    exact pow_ne_zero 2 hsin.ne'
  -- the action on `γ` and `δ`
  have hpowγ : ((refl M γ * refl M δ) ^ (n + 1)) γ = γ := by
    rw [refl_mul_refl_pow_left hγ hδ hγδ, c1, c0]
    module
  have hpowδ : ((refl M γ * refl M δ) ^ (n + 1)) δ = δ := by
    rw [refl_mul_refl_pow_right hγ hδ hγδ]
    have c0' : cheb (cos θ) (2 * n + 2) = 0 := c0
    rw [c0', c2]
    module
  refine LinearMap.ext fun v => ?_
  -- decompose `v = a γ + b δ + q` with `q` orthogonal to `γ` and `δ`
  set x := bil M γ v with hx
  set y := bil M δ v with hy
  set a := (x + cos θ * y) / (1 - cos θ ^ 2) with ha
  set b := (y + cos θ * x) / (1 - cos θ ^ 2) with hb
  set q := v - a • γ - b • δ with hq
  have hδγ : bil M δ γ = -cos θ := by rw [bil_comm, hγδ]
  have hqγ : bil M γ q = 0 := by
    simp only [hq, map_sub, map_smul, smul_eq_mul, hγ, hγδ, ← hx]
    rw [ha, hb]
    field_simp
    ring
  have hqδ : bil M δ q = 0 := by
    simp only [hq, map_sub, map_smul, smul_eq_mul, hδ, hδγ, ← hy]
    rw [ha, hb]
    field_simp
    ring
  have hfix : (refl M γ * refl M δ) q = q := by
    rw [Module.End.mul_apply, refl_eq_self_of_bil_eq_zero hqδ, refl_eq_self_of_bil_eq_zero hqγ]
  have hpowq : ((refl M γ * refl M δ) ^ (n + 1)) q = q := by
    rw [Module.End.pow_apply]
    exact Function.iterate_fixed hfix _
  have hv : v = a • γ + b • δ + q := by rw [hq]; module
  rw [Module.End.one_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, hpowγ, hpowδ, hpowq]
  exact hv.symm

end TwoReflections

/-! ### The geometric representation -/

variable {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The simple reflections `σ_i = refl α_i` satisfy the Coxeter relations. -/
theorem isLiftable_refl : M.IsLiftable fun i => refl M (simpleRoot i) := by
  intro i j
  rcases Nat.lt_or_ge (M i j) 2 with h | h
  · have h01 : M i j = 0 ∨ M i j = 1 := by omega
    rcases h01 with hij | hij
    · rw [hij, pow_zero]
    · have : i = j := by
        by_contra hne
        exact M.off_diagonal i j hne hij
      subst this
      rw [hij, pow_one]
      exact refl_mul_refl_self (bil_simpleRoot_self M i)
  · exact refl_mul_refl_pow_eq_one h (bil_simpleRoot_self M i) (bil_simpleRoot_self M j)
      (bil_simpleRoot_simpleRoot M i j)

/-- The geometric representation `W → GL(V)`, `s_i ↦ σ_i` (paper, (2.1)). -/
noncomputable def rho : W →* Module.End ℝ (B →₀ ℝ) :=
  cs.lift ⟨fun i => refl M (simpleRoot i), isLiftable_refl⟩

/-- `v` is a root: `v = w α_i` for some `w ∈ W` and some simple root `α_i`. -/
def IsRoot (v : B →₀ ℝ) : Prop := ∃ (w : W) (i : B), v = rho cs w (simpleRoot i)

/-- All coordinates of `v` are `≥ 0`. -/
def Nonneg (v : B →₀ ℝ) : Prop := ∀ i, 0 ≤ v i

/-- All coordinates of `v` are `≤ 0`. -/
def Nonpos (v : B →₀ ℝ) : Prop := ∀ i, v i ≤ 0

/-- `v` is a positive root: a root all of whose coordinates are nonnegative. -/
def IsPosRoot (v : B →₀ ℝ) : Prop := IsRoot cs v ∧ ∀ i, 0 ≤ v i

/-- `γ ∈ N(w)`: `γ` is a positive root and `w γ` is a negative root. -/
def IsInversion (w : W) (γ : B →₀ ℝ) : Prop := IsPosRoot cs γ ∧ ∀ i, rho cs w γ i ≤ 0

/-- A finite set of positive roots is *2-spherical* (paper, Appendix B) if `|B(α, β)| < 1` for
all distinct `α, β` in it. By Lemma 2.5 this means that the corresponding hyperplanes form an
intersecting set (Definition 2.8). -/
def TwoSpherical (Q : Finset (B →₀ ℝ)) : Prop :=
  (∀ γ ∈ Q, IsPosRoot cs γ) ∧ ∀ γ ∈ Q, ∀ δ ∈ Q, γ ≠ δ → |bil M γ δ| < 1

/-- `γ` *dominates* `δ` (paper, Appendix B): `w δ` is negative whenever `w γ` is negative. -/
def Dom (γ δ : B →₀ ℝ) : Prop := ∀ w : W, Nonpos (rho cs w γ) → Nonpos (rho cs w δ)

end LusztigBound
