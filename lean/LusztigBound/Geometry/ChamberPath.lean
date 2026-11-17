/-
The path of chambers from `xC` to `xyC` (paper, §2.3): Lemma 2.14, Lemma 2.15, Corollary 2.16.

Every chamber `wC` contains the point `pt cs w = w c₀`, where `c₀ ∈ C` takes the value `1` on
every simple root. A root hyperplane `H_γ` separates `uC` and `wC` if and only if
`⟨pt u, γ⟩ ⟨pt w, γ⟩ < 0`, so statements about chambers and root hyperplanes become statements
about the signs of real numbers.
-/
import LusztigBound.Defs.ChamberPath
import LusztigBound.Geometry.Separation
import LusztigBound.Reduction.Deletion

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Signs of real numbers -/

theorem mul_pos_iff_of_ne {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · exact ⟨fun _ => ⟨fun h => absurd h (lt_asymm h1), fun h => absurd h (lt_asymm h2)⟩,
      fun _ => mul_pos_of_neg_of_neg h1 h2⟩
  · exact ⟨fun h => absurd h (lt_asymm (mul_neg_of_neg_of_pos h1 h2)),
      fun h => absurd (h.mpr h2) (lt_asymm h1)⟩
  · exact ⟨fun h => absurd h (lt_asymm (mul_neg_of_pos_of_neg h1 h2)),
      fun h => absurd (h.mp h1) (lt_asymm h2)⟩
  · exact ⟨fun _ => ⟨fun _ => h2, fun _ => h1⟩, fun _ => mul_pos h1 h2⟩

theorem mul_neg_iff_of_ne {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b < 0 ↔ ¬(0 < a ↔ 0 < b) := by
  rw [← mul_pos_iff_of_ne ha hb, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (mul_ne_zero ha hb)⟩

/-- If `a`, `c` have the same sign and `b`, `c` have the same sign, so do `a`, `b`. -/
theorem mul_pos_of_mul_pos_of_mul_pos {a b c : ℝ} (h1 : 0 < a * c) (h2 : 0 < b * c) :
    0 < a * b := by
  have hc : 0 < c * c := mul_self_pos.mpr (by rintro rfl; simp at h1)
  have h3 : (a * b) * (c * c) = (a * c) * (b * c) := by ring
  have h4 : 0 < (a * b) * (c * c) := h3 ▸ mul_pos h1 h2
  by_contra hcon
  nlinarith [not_lt.mp hcon]

theorem mul_neg_of_mul_pos_of_mul_neg {a b c : ℝ} (h1 : 0 < a * c) (h2 : b * c < 0) :
    a * b < 0 := by
  have hc : 0 < c * c := mul_self_pos.mpr (by rintro rfl; simp at h1)
  have h3 : (a * b) * (c * c) = (a * c) * (b * c) := by ring
  have h4 : (a * b) * (c * c) < 0 := h3 ▸ mul_neg_of_pos_of_neg h1 h2
  by_contra hcon
  nlinarith [not_lt.mp hcon]

theorem mul_nonpos_of_mul_pos_of_mul_nonpos {a b c : ℝ} (h1 : 0 < a * c) (h2 : b * c ≤ 0) :
    a * b ≤ 0 := by
  have hc : 0 < c * c := mul_self_pos.mpr (by rintro rfl; simp at h1)
  have h3 : (a * b) * (c * c) = (a * c) * (b * c) := by ring
  have h4 : (a * b) * (c * c) ≤ 0 := by
    rw [h3]
    nlinarith
  by_contra hcon
  nlinarith [not_le.mp hcon]

theorem mul_pos_of_mul_neg_of_mul_neg {a b c : ℝ} (h1 : a * c < 0) (h2 : b * c < 0) :
    0 < a * b := by
  have hc : 0 < c * c := mul_self_pos.mpr (by rintro rfl; simp at h1)
  have h3 : (a * b) * (c * c) = (a * c) * (b * c) := by ring
  have h4 : 0 < (a * b) * (c * c) := h3 ▸ mul_pos_of_neg_of_neg h1 h2
  by_contra hcon
  nlinarith [not_lt.mp hcon]

theorem mul_nonpos_of_mul_nonneg_of_mul_neg {a b c : ℝ} (h1 : 0 ≤ a * c) (h2 : b * c < 0) :
    a * b ≤ 0 := by
  have hc : 0 < c * c := mul_self_pos.mpr (by rintro rfl; simp at h2)
  have h3 : (a * b) * (c * c) = (a * c) * (b * c) := by ring
  have h4 : (a * b) * (c * c) ≤ 0 := by
    rw [h3]
    nlinarith
  by_contra hcon
  nlinarith [not_le.mp hcon]

/-- If `p` and `k` have the same sign, then `F p < 0` if and only if `F k < 0`. -/
theorem mul_neg_iff_of_mul_pos {p k F : ℝ} (h : 0 < p * k) : F * p < 0 ↔ F * k < 0 := by
  constructor
  · intro hF
    have := mul_neg_of_mul_pos_of_mul_neg (a := k) (b := F) (c := p) (by rwa [mul_comm]) hF
    rwa [mul_comm]
  · intro hF
    have := mul_neg_of_mul_pos_of_mul_neg (a := p) (b := F) (c := k) h hF
    rwa [mul_comm]

/-- Signs relative to a pivot `c`: `a`, `b` both have the sign of `c`. -/
theorem sgn_pp {c a b : ℝ} (h1 : 0 < c * a) (h2 : 0 < c * b) : 0 < a * b :=
  mul_pos_of_mul_pos_of_mul_pos (c := c) (by rwa [mul_comm]) (by rwa [mul_comm])

theorem sgn_pn {c a b : ℝ} (h1 : 0 < c * a) (h2 : c * b < 0) : a * b < 0 :=
  mul_neg_of_mul_pos_of_mul_neg (c := c) (by rwa [mul_comm]) (by rwa [mul_comm])

theorem sgn_np {c a b : ℝ} (h1 : c * a < 0) (h2 : 0 < c * b) : a * b < 0 := by
  rw [mul_comm]
  exact sgn_pn h2 h1

theorem sgn_nn {c a b : ℝ} (h1 : c * a < 0) (h2 : c * b < 0) : 0 < a * b :=
  mul_pos_of_mul_neg_of_mul_neg (c := c) (by rwa [mul_comm]) (by rwa [mul_comm])

/-! ### A point in each chamber -/

/-- The point `w c₀` of the chamber `wC`, where `c₀ ∈ C` is the functional taking the value `1`
on every simple root. -/
noncomputable def pt (w : W) : Module.Dual ℝ (B →₀ ℝ) :=
  dualAct cs w coordSum

theorem pt_mem_chamber (w : W) : pt cs w ∈ chamber cs w :=
  Set.mem_image_of_mem _ coordSum_mem_fundChamber

theorem pt_mul_apply (u w : W) (γ : B →₀ ℝ) : pt cs (u * w) γ = pt cs w (rho cs u⁻¹ γ) := by
  show coordSum (rho cs (u * w)⁻¹ γ) = coordSum (rho cs w⁻¹ (rho cs u⁻¹ γ))
  rw [mul_inv_rev, rho_mul]

theorem dualAct_mem_titsConeInterior [Finite B] (w : W) {f : Module.Dual ℝ (B →₀ ℝ)}
    (hf : f ∈ titsConeInterior cs) : dualAct cs w f ∈ titsConeInterior cs := by
  rw [mem_titsConeInterior_iff] at hf ⊢
  exact hf.comp_rho w⁻¹

theorem pt_mem_titsConeInterior [Finite B] (w : W) : pt cs w ∈ titsConeInterior cs :=
  dualAct_mem_titsConeInterior cs w
    ((mem_titsConeInterior_iff cs).mpr (inD_coordSum cs))

theorem pt_pos {w : W} {γ : B →₀ ℝ} (h : Nonneg (rho cs w⁻¹ γ)) (h0 : γ ≠ 0) :
    0 < pt cs w γ :=
  pos_of_mem_chamber cs (pt_mem_chamber cs w) h h0

theorem pt_neg {w : W} {γ : B →₀ ℝ} (h : Nonpos (rho cs w⁻¹ γ)) (h0 : γ ≠ 0) :
    pt cs w γ < 0 :=
  neg_of_mem_chamber cs (pt_mem_chamber cs w) h h0

/-- A point of a chamber does not lie on a root hyperplane. -/
theorem pt_ne_zero (w : W) {γ : B →₀ ℝ} (hγ : IsRoot cs γ) : pt cs w γ ≠ 0 := by
  rcases (hγ.map_rho w⁻¹).nonneg_or_nonpos with h | h
  · exact (pt_pos cs h hγ.ne_zero).ne'
  · exact (pt_neg cs h hγ.ne_zero).ne

theorem pt_mul_pos_iff {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (u w : W) :
    0 < pt cs u γ * pt cs w γ ↔ (0 < pt cs u γ ↔ 0 < pt cs w γ) :=
  mul_pos_iff_of_ne (pt_ne_zero cs u hγ) (pt_ne_zero cs w hγ)

theorem pt_mul_neg_iff {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (u w : W) :
    pt cs u γ * pt cs w γ < 0 ↔ ¬(0 < pt cs u γ ↔ 0 < pt cs w γ) :=
  mul_neg_iff_of_ne (pt_ne_zero cs u hγ) (pt_ne_zero cs w hγ)

/-- `H_γ` separates the chambers `xC` and `yC` iff it separates the points `pt x` and `pt y`. -/
theorem separates_chamber_iff_pt {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (x y : W) :
    Separates γ (chamber cs x) (chamber cs y) ↔ pt cs x γ * pt cs y γ < 0 := by
  constructor
  · intro h
    exact h _ (pt_mem_chamber cs x) _ (pt_mem_chamber cs y)
  · intro h
    rcases separates_or_sameSide_chamber cs hγ x y with h' | h'
    · exact h'
    · exact absurd (h' _ (pt_mem_chamber cs x) _ (pt_mem_chamber cs y)) (not_lt.mpr h.le)

theorem sameSide_chamber_iff_pt {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (x y : W) :
    SameSide γ (chamber cs x) (chamber cs y) ↔ 0 < pt cs x γ * pt cs y γ := by
  constructor
  · intro h
    exact h _ (pt_mem_chamber cs x) _ (pt_mem_chamber cs y)
  · intro h
    rcases separates_or_sameSide_chamber cs hγ x y with h' | h'
    · exact absurd (h' _ (pt_mem_chamber cs x) _ (pt_mem_chamber cs y)) (not_lt.mpr h.le)
    · exact h'

/-- For chambers, "not separated by `H_γ`" means "on the same side of `H_γ`". -/
theorem not_separates_chamber_iff_pt {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (x y : W) :
    ¬Separates γ (chamber cs x) (chamber cs y) ↔ 0 < pt cs x γ * pt cs y γ := by
  rw [separates_chamber_iff_pt cs hγ, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h
    (mul_ne_zero (pt_ne_zero cs x hγ) (pt_ne_zero cs y hγ)).symm, le_of_lt⟩

/-! ### Roots and hyperplanes -/

theorem hyperplane_mem_rootHyperplanes {γ : B →₀ ℝ} (hγ : IsRoot cs γ) :
    hyperplane γ ∈ rootHyperplanes cs := by
  rcases hγ.nonneg_or_nonpos with h | h
  · exact ⟨γ, ⟨hγ, h⟩, rfl⟩
  · exact ⟨-γ, ⟨hγ.neg, h.neg⟩, (hyperplane_neg γ).symm⟩

/-- Two roots with the same hyperplane differ by a sign. -/
theorem IsRoot.eq_or_eq_neg_of_hyperplane_eq {γ γ' : B →₀ ℝ} (hγ : IsRoot cs γ)
    (hγ' : IsRoot cs γ') (h : hyperplane γ = hyperplane γ') : γ = γ' ∨ γ = -γ' := by
  rcases hγ.nonneg_or_nonpos with hn | hn
  · exact (hyperplane_eq_iff cs ⟨hγ, hn⟩ hγ').mp h
  · have h' : hyperplane (-γ) = hyperplane γ' := by rw [hyperplane_neg, h]
    rcases (hyperplane_eq_iff cs ⟨hγ.neg, hn.neg⟩ hγ').mp h' with e | e
    · right
      rw [← e, neg_neg]
    · left
      exact neg_injective e

theorem pt_mul_pt_eq_of_hyperplane_eq {γ γ' : B →₀ ℝ} (hγ : IsRoot cs γ) (hγ' : IsRoot cs γ')
    (h : hyperplane γ = hyperplane γ') (u w : W) :
    pt cs u γ * pt cs w γ = pt cs u γ' * pt cs w γ' := by
  rcases hγ.eq_or_eq_neg_of_hyperplane_eq cs hγ' h with rfl | rfl
  · rfl
  · rw [map_neg, map_neg, neg_mul_neg]

/-! ### The path of chambers -/

@[simp] theorem pathElt_zero (x : W) (ω : List B) : pathElt cs x ω 0 = x := by
  simp [pathElt]

theorem pathElt_succ (x : W) (ω : List B) {j : ℕ} (hj : j < ω.length) :
    pathElt cs x ω (j + 1) = pathElt cs x ω j * cs.simple ω[j] := by
  simp only [pathElt]
  rw [List.take_succ_eq_append_getElem hj, wordProd_append, wordProd_singleton, mul_assoc]

theorem pathElt_of_length_le (x : W) (ω : List B) {j : ℕ} (hj : ω.length ≤ j) :
    pathElt cs x ω j = x * cs.wordProd ω := by
  simp only [pathElt]
  rw [List.take_of_length_le hj]

theorem pathElt_eq_mul_wordProd (x : W) (ω : List B) {j m : ℕ} (h : j ≤ m) :
    pathElt cs x ω m = pathElt cs x ω j * cs.wordProd ((ω.take m).drop j) := by
  have e : ω.take j ++ (ω.take m).drop j = ω.take m := by
    have := List.take_append_drop j (ω.take m)
    rwa [List.take_take, min_eq_left h] at this
  simp only [pathElt]
  rw [mul_assoc, ← wordProd_append, e]

theorem wallRoot_eq (x : W) (ω : List B) {j : ℕ} (hj : j < ω.length) :
    wallRoot cs x ω j = rho cs (pathElt cs x ω j) (simpleRoot ω[j]) := by
  simp [wallRoot, hj]

theorem wallRefl_eq (x : W) (ω : List B) {j : ℕ} (hj : j < ω.length) :
    wallRefl cs x ω j = pathElt cs x ω j * cs.simple ω[j] * (pathElt cs x ω j)⁻¹ := by
  simp [wallRefl, hj]

theorem wallRefl_of_length_le (x : W) (ω : List B) {j : ℕ} (hj : ω.length ≤ j) :
    wallRefl cs x ω j = 1 := by
  simp [wallRefl, hj]

theorem isRoot_wallRoot (x : W) (ω : List B) {j : ℕ} (hj : j < ω.length) :
    IsRoot cs (wallRoot cs x ω j) := by
  rw [wallRoot_eq cs x ω hj]
  exact (isRoot_simpleRoot cs _).map_rho _

/-- `σ_n` acts on `V` as the reflection in the root of `H_n`. -/
theorem rho_wallRefl (x : W) (ω : List B) {j : ℕ} (hj : j < ω.length) :
    rho cs (wallRefl cs x ω j) = refl M (wallRoot cs x ω j) := by
  rw [wallRefl_eq cs x ω hj, wallRoot_eq cs x ω hj, rho_conj_simple]

/-- `σ_n x_n = x_n s_{i_n}`. -/
theorem wallRefl_mul_pathElt (x : W) (ω : List B) {j : ℕ} (hj : j < ω.length) :
    wallRefl cs x ω j * pathElt cs x ω j = pathElt cs x ω (j + 1) := by
  rw [wallRefl_eq cs x ω hj, pathElt_succ cs x ω hj, inv_mul_cancel_right]

/-- (Paper, discussion before Lemma 2.14.) The chambers `x̃_j C` with `j ≤ m` lie on the positive
side of the wall between `x̃_m C` and `x̃_{m+1} C`. -/
theorem pt_pathElt_wallRoot_pos {x : W} {ω : List B} (hω : cs.IsReduced ω) {j m : ℕ}
    (hjm : j ≤ m) (hm : m < ω.length) :
    0 < pt cs (pathElt cs x ω j) (wallRoot cs x ω m) := by
  rw [wallRoot_eq cs x ω hm]
  apply pt_pos
  · rw [← rho_mul, pathElt_eq_mul_wordProd cs x ω hjm, inv_mul_cancel_left]
    apply nonneg_rho_simpleRoot
    have hred : cs.IsReduced ((ω.take (m + 1)).drop j) := (hω.take (m + 1)).drop j
    have e : (ω.take (m + 1)).drop j = (ω.take m).drop j ++ [ω[m]] := by
      rw [List.take_succ_eq_append_getElem hm, List.drop_append_of_le_length]
      rw [List.length_take]
      exact le_min hjm (hjm.trans hm.le)
    rw [e] at hred
    have h1 := hred.eq
    rw [wordProd_append, wordProd_singleton, List.length_append, List.length_singleton] at h1
    have h2 : cs.IsReduced ((ω.take m).drop j) := (hω.take m).drop j
    rw [cs.not_isRightDescent_iff, h1, h2.eq]
  · exact ((isRoot_simpleRoot cs _).map_rho _).ne_zero

/-- (Paper, discussion before Lemma 2.14.) The chambers `x̃_l C` with `l > m` lie on the negative
side of the wall between `x̃_m C` and `x̃_{m+1} C`. -/
theorem pt_pathElt_wallRoot_neg {x : W} {ω : List B} (hω : cs.IsReduced ω) {m l : ℕ}
    (hml : m < l) (hl : l ≤ ω.length) :
    pt cs (pathElt cs x ω l) (wallRoot cs x ω m) < 0 := by
  have hm : m < ω.length := lt_of_lt_of_le hml hl
  rw [wallRoot_eq cs x ω hm]
  apply pt_neg
  · rw [← rho_mul, pathElt_eq_mul_wordProd cs x ω (Nat.succ_le_of_lt hml),
      pathElt_succ cs x ω hm]
    have e : (pathElt cs x ω m * cs.simple ω[m] * cs.wordProd ((ω.take l).drop (m + 1)))⁻¹ *
        pathElt cs x ω m = (cs.wordProd ((ω.take l).drop (m + 1)))⁻¹ * cs.simple ω[m] := by
      have hs : (cs.simple ω[m])⁻¹ = cs.simple ω[m] := cs.inv_simple _
      rw [mul_inv_rev, mul_inv_rev, hs]
      group
    rw [e, rho_mul, rho_simple_simpleRoot, map_neg]
    apply Nonneg.neg
    apply nonneg_rho_simpleRoot
    have hred : cs.IsReduced ((ω.take l).drop m) := (hω.take l).drop m
    have e2 : (ω.take l).drop m = ω[m] :: (ω.take l).drop (m + 1) := by
      have hlen : m < (ω.take l).length := by
        rw [List.length_take]
        exact lt_min hml hm
      rw [List.drop_eq_getElem_cons hlen]
      simp
    have h1 := hred.eq
    rw [e2, wordProd_cons, List.length_cons] at h1
    have h2 : cs.IsReduced ((ω.take l).drop (m + 1)) := (hω.take l).drop (m + 1)
    have h3 : cs.length ((cs.wordProd ((ω.take l).drop (m + 1)))⁻¹ * cs.simple ω[m]) =
        cs.length (cs.simple ω[m] * cs.wordProd ((ω.take l).drop (m + 1))) := by
      rw [← cs.length_inv, mul_inv_rev, inv_inv, cs.inv_simple]
    rw [cs.not_isRightDescent_iff, h3, h1, cs.length_inv, h2.eq]
  · exact ((isRoot_simpleRoot cs _).map_rho _).ne_zero

/-- (Paper, discussion before Lemma 2.14.) A root hyperplane separating `x̃_j C` and `x̃_k C`
(`j ≤ k`) is one of the walls crossed between them. -/
theorem exists_wall_of_pt_mul_neg {x : W} {ω : List B} {γ : B →₀ ℝ} (hγ : IsRoot cs γ)
    {j : ℕ} : ∀ k, j ≤ k → k ≤ ω.length →
      pt cs (pathElt cs x ω j) γ * pt cs (pathElt cs x ω k) γ < 0 →
      ∃ m, j ≤ m ∧ m < k ∧ (γ = wallRoot cs x ω m ∨ γ = -wallRoot cs x ω m) := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base =>
    intro _ h
    exact absurd h (not_lt.mpr (mul_self_nonneg _))
  | succ k hjk ih =>
    intro hk h
    have hk' : k < ω.length := hk
    by_cases h1 : pt cs (pathElt cs x ω j) γ * pt cs (pathElt cs x ω k) γ < 0
    · obtain ⟨m, hm1, hm2, hm3⟩ := ih hk'.le h1
      exact ⟨m, hm1, Nat.lt_succ_of_lt hm2, hm3⟩
    · refine ⟨k, hjk, Nat.lt_succ_self k, ?_⟩
      have h2 : pt cs (pathElt cs x ω k) γ * pt cs (pathElt cs x ω (k + 1)) γ < 0 := by
        rw [pt_mul_neg_iff cs hγ] at h h1 ⊢
        tauto
      rw [pathElt_succ cs x ω hk', ← separates_chamber_iff_pt cs hγ,
        separates_chamber_mul_simple_iff cs hγ] at h2
      rw [wallRoot_eq cs x ω hk']
      exact h2

/-- A root hyperplane separating `x̃_j C` and `x̃_k C` also separates `x̃_j C` and `x̃_l C` for
`j ≤ k ≤ l`: a reduced path crosses every hyperplane at most once. -/
theorem pt_mul_neg_of_le {x : W} {ω : List B} (hω : cs.IsReduced ω) {γ : B →₀ ℝ}
    (hγ : IsRoot cs γ) {j k l : ℕ} (hjk : j ≤ k) (hkl : k ≤ l) (hl : l ≤ ω.length)
    (h : pt cs (pathElt cs x ω j) γ * pt cs (pathElt cs x ω k) γ < 0) :
    pt cs (pathElt cs x ω j) γ * pt cs (pathElt cs x ω l) γ < 0 := by
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_wall_of_pt_mul_neg cs hγ k hjk (hkl.trans hl) h
  have p1 := pt_pathElt_wallRoot_pos cs (x := x) hω hm1 (show m < ω.length by omega)
  have p2 := pt_pathElt_wallRoot_neg cs (x := x) hω (show m < l by omega) hl
  rcases hm3 with rfl | rfl
  · exact mul_neg_of_pos_of_neg p1 p2
  · rw [map_neg, map_neg, neg_mul_neg]
    exact mul_neg_of_pos_of_neg p1 p2

/-! ### The elements `e_n` -/

theorem reflProd_succ_of_mem (x : W) (ω : List B) {I : Finset ℕ} {k : ℕ} (hk : k ∈ I) :
    reflProd cs x ω I (k + 1) = wallRefl cs x ω k * reflProd cs x ω I k := by
  simp [reflProd, hk]

theorem reflProd_succ_of_notMem (x : W) (ω : List B) {I : Finset ℕ} {k : ℕ} (hk : k ∉ I) :
    reflProd cs x ω I (k + 1) = reflProd cs x ω I k := by
  simp [reflProd, hk]

/-- `e` does not change along positions that are not in `I`. -/
theorem reflProd_eq_of_forall_notMem (x : W) (ω : List B) {I : Finset ℕ} {k : ℕ} :
    ∀ l, k ≤ l → (∀ j, k ≤ j → j < l → j ∉ I) →
      reflProd cs x ω I l = reflProd cs x ω I k := by
  intro l hkl
  induction l, hkl using Nat.le_induction with
  | base => intro _; rfl
  | succ l hkl ih =>
    intro h
    rw [reflProd_succ_of_notMem cs x ω (h l hkl (Nat.lt_succ_self l))]
    exact ih fun j hj1 hj2 => h j hj1 (Nat.lt_succ_of_lt hj2)

/-- `e_{n-1} x'_n = x_n` (paper, proof of Lemma 2.15), where `x'_n` is obtained from `x_n` by
omitting the letters at the positions of `I`. -/
theorem reflProd_mul_deleted (x : W) (ω : List B) (I : Finset ℕ) : ∀ k,
    reflProd cs x ω I k * (x * cs.wordProd (deleteFrom I 0 (ω.take k))) = pathElt cs x ω k := by
  intro k
  induction k with
  | zero => simp [reflProd, pathElt, deleteFrom_nil]
  | succ k ih =>
    by_cases hk : k < ω.length
    · have e : deleteFrom I 0 (ω.take (k + 1)) =
          deleteFrom I 0 (ω.take k) ++ deleteFrom I k [ω[k]] := by
        rw [List.take_succ_eq_append_getElem hk, deleteFrom_append]
        congr 2
        rw [List.length_take, Nat.zero_add]
        exact min_eq_left hk.le
      by_cases hI : k ∈ I
      · rw [reflProd_succ_of_mem cs x ω hI, e, deleteFrom_cons_of_mem hI, deleteFrom_nil,
          List.append_nil, mul_assoc, ih, wallRefl_mul_pathElt cs x ω hk]
      · rw [reflProd_succ_of_notMem cs x ω hI, e, deleteFrom_cons_of_notMem hI, deleteFrom_nil,
          wordProd_append, wordProd_singleton, pathElt_succ cs x ω hk, ← ih]
        simp only [mul_assoc]
    · have hk' : ω.length ≤ k := not_lt.mp hk
      have e1 : reflProd cs x ω I (k + 1) = reflProd cs x ω I k := by
        by_cases hI : k ∈ I
        · rw [reflProd_succ_of_mem cs x ω hI, wallRefl_of_length_le cs x ω hk', one_mul]
        · exact reflProd_succ_of_notMem cs x ω hI
      rw [e1, pathElt_of_length_le cs x ω (Nat.le_succ_of_le hk'),
        List.take_of_length_le (Nat.le_succ_of_le hk'), ← pathElt_of_length_le cs x ω hk',
        ← ih, List.take_of_length_le hk']

/-- **Lemma 2.15** for points: `e_{n-1} C` lies on the negative side of `H_n`. -/
theorem pt_reflProd_wallRoot_neg {x : W} {ω : List B} {I : Finset ℕ}
    (hI : IsDeletionSequence cs x ω I) {i : ℕ} (hi : i ∈ I) :
    pt cs (reflProd cs x ω I i) (wallRoot cs x ω i) < 0 := by
  obtain ⟨hil, hdesc⟩ := hI i hi
  rw [wallRoot_eq cs x ω hil]
  apply pt_neg
  · rw [← rho_mul]
    have e : (reflProd cs x ω I i)⁻¹ * pathElt cs x ω i =
        x * cs.wordProd (deleteFrom I 0 (ω.take i)) := by
      rw [← reflProd_mul_deleted cs x ω I i, inv_mul_cancel_left]
    rw [e]
    exact nonpos_rho_simpleRoot cs hdesc
  · exact ((isRoot_simpleRoot cs _).map_rho _).ne_zero

/-- **Corollary 2.16** for points: `e_n C` lies on the positive side of `H_n`. -/
theorem pt_reflProd_succ_wallRoot_pos {x : W} {ω : List B} {I : Finset ℕ}
    (hI : IsDeletionSequence cs x ω I) {i : ℕ} (hi : i ∈ I) :
    0 < pt cs (reflProd cs x ω I (i + 1)) (wallRoot cs x ω i) := by
  have hil : i < ω.length := hI.lt_length hi
  have hroot := isRoot_wallRoot cs x ω hil
  have hinv : rho cs (wallRefl cs x ω i)⁻¹ = refl M (wallRoot cs x ω i) := by
    have h1 : rho cs (wallRefl cs x ω i)⁻¹ * rho cs (wallRefl cs x ω i) = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : refl M (wallRoot cs x ω i) * refl M (wallRoot cs x ω i) = 1 :=
      refl_mul_refl_self hroot.bil_self
    calc rho cs (wallRefl cs x ω i)⁻¹
        = rho cs (wallRefl cs x ω i)⁻¹ *
            (refl M (wallRoot cs x ω i) * refl M (wallRoot cs x ω i)) := by rw [h2, mul_one]
      _ = rho cs (wallRefl cs x ω i)⁻¹ * rho cs (wallRefl cs x ω i) *
            refl M (wallRoot cs x ω i) := by rw [rho_wallRefl cs x ω hil, mul_assoc]
      _ = refl M (wallRoot cs x ω i) := by rw [h1, one_mul]
  rw [reflProd_succ_of_mem cs x ω hi, pt_mul_apply, hinv, refl_self hroot.bil_self, map_neg,
    neg_pos]
  exact pt_reflProd_wallRoot_neg cs hI hi

/-! ### Lemma 2.14, Lemma 2.15, Corollary 2.16 -/

/-- **Lemma 2.14.** For positions `i₁ ≤ i` of a reduced word, the chambers `x̃_{i₁} C` and
`x̃_i C` lie on the same side of the wall `x̃_i H_{α_{s_i}}`, while `x̃_{i+1} C = x̃_i s_i C` lies
on the other side. -/
theorem sameSide_and_separates_wallRoot {x : W} {ω : List B} (hω : cs.IsReduced ω) {i₁ i : ℕ}
    (h : i₁ ≤ i) (hi : i < ω.length) :
    SameSide (wallRoot cs x ω i) (chamber cs (pathElt cs x ω i₁))
        (chamber cs (pathElt cs x ω i)) ∧
      Separates (wallRoot cs x ω i) (chamber cs (pathElt cs x ω i₁))
        (chamber cs (pathElt cs x ω (i + 1))) := by
  have hroot := isRoot_wallRoot cs x ω hi
  have p1 := pt_pathElt_wallRoot_pos cs (x := x) hω h hi
  have p2 := pt_pathElt_wallRoot_pos cs (x := x) hω (le_refl i) hi
  have p3 := pt_pathElt_wallRoot_neg cs (x := x) hω (Nat.lt_succ_self i) hi
  rw [sameSide_chamber_iff_pt cs hroot, separates_chamber_iff_pt cs hroot]
  exact ⟨mul_pos p1 p2, mul_neg_of_pos_of_neg p1 p3⟩

/-- **Lemma 2.15.** The hyperplane `H_n` separates `x_1 C` and `e_{n-1} C`. -/
theorem separates_wallRoot_reflProd {x : W} {ω : List B} (hω : cs.IsReduced ω) {I : Finset ℕ}
    (hI : IsDeletionSequence cs x ω I) {i₁ i : ℕ} (h : i₁ ≤ i) (hi : i ∈ I) :
    Separates (wallRoot cs x ω i) (chamber cs (pathElt cs x ω i₁))
      (chamber cs (reflProd cs x ω I i)) := by
  have hil : i < ω.length := hI.lt_length hi
  rw [separates_chamber_iff_pt cs (isRoot_wallRoot cs x ω hil)]
  exact mul_neg_of_pos_of_neg (pt_pathElt_wallRoot_pos cs hω h hil)
    (pt_reflProd_wallRoot_neg cs hI hi)

/-- **Corollary 2.16.** The chambers `x_1 C` and `e_n C` lie on the same side of `H_n`. -/
theorem sameSide_wallRoot_reflProd_succ {x : W} {ω : List B} (hω : cs.IsReduced ω)
    {I : Finset ℕ} (hI : IsDeletionSequence cs x ω I) {i₁ i : ℕ} (h : i₁ ≤ i) (hi : i ∈ I) :
    SameSide (wallRoot cs x ω i) (chamber cs (pathElt cs x ω i₁))
      (chamber cs (reflProd cs x ω I (i + 1))) := by
  have hil : i < ω.length := hI.lt_length hi
  rw [sameSide_chamber_iff_pt cs (isRoot_wallRoot cs x ω hil)]
  exact mul_pos (pt_pathElt_wallRoot_pos cs hω h hil) (pt_reflProd_succ_wallRoot_pos cs hI hi)

end LusztigBound
