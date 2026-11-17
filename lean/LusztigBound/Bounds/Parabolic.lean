/-
Standard parabolic subgroups `W_I`: descents, reduced words, longest elements, inversions and
roots of `W_I`, and the dihedral subgroups `W_{i,j}`.
-/
import LusztigBound.Bounds.Conjecture
import Mathlib.Data.Set.Finite.List

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Descents and reduced words -/

theorem parabolic_mono {I J : Set B} (h : I ⊆ J) : parabolic cs I ≤ parabolic cs J :=
  Subgroup.closure_mono (Set.image_mono h)

theorem simple_mem_parabolic {I : Set B} {i : B} (hi : i ∈ I) : cs.simple i ∈ parabolic cs I :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

/-- An element of `W_I` does not change the coordinates outside `I`. -/
theorem rho_apply_of_mem_parabolic {I : Set B} {y : W} (hy : y ∈ parabolic cs I) {j : B}
    (hj : j ∉ I) (v : B →₀ ℝ) : rho cs y v j = v j := by
  induction hy using Subgroup.closure_induction generalizing v with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [rho_simple, refl_apply, Finsupp.sub_apply, Finsupp.smul_apply,
      simpleRoot_apply_of_ne hij, smul_zero, sub_zero]
  | one => rw [rho_one]
  | mul x y _ _ ihx ihy => rw [rho_mul, ihx, ihy]
  | inv x _ ih =>
    have h := ih (rho cs x⁻¹ v)
    rw [rho_rho_inv] at h
    exact h.symm

/-- A vector fixed by the simple reflections `s_i`, `i ∈ I`, is fixed by `W_I`. -/
theorem rho_eq_self_of_mem_parabolic {I : Set B} {v : B →₀ ℝ}
    (hv : ∀ i ∈ I, rho cs (cs.simple i) v = v) {w : W} (hw : w ∈ parabolic cs I) :
    rho cs w v = v := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hv i hi
  | one => rw [rho_one]
  | mul x y _ _ ihx ihy => rw [rho_mul, ihy, ihx]
  | inv x _ ih =>
    conv_lhs => rw [← ih]
    rw [rho_inv_rho]

/-- The right descents of an element of `W_I` lie in `I`. -/
theorem not_isRightDescent_of_mem_parabolic {I : Set B} {y : W} (hy : y ∈ parabolic cs I)
    {j : B} (hj : j ∉ I) : ¬cs.IsRightDescent y j := fun hd => by
  have h1 := nonpos_rho_simpleRoot cs hd j
  rw [rho_apply_of_mem_parabolic cs hy hj, simpleRoot_apply_self] at h1
  linarith

/-- The letters of a reduced word of an element of `W_I` lie in `I`. -/
theorem mem_of_mem_reduced_word {I : Set B} : ∀ ω : List B, cs.IsReduced ω →
    cs.wordProd ω ∈ parabolic cs I → ∀ s ∈ ω, s ∈ I := by
  intro ω
  induction ω using List.reverseRecOn with
  | nil =>
    intro _ _ s hs
    simp at hs
  | append_singleton ω t ih =>
    intro hω hmem s hs
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have hcancel : cs.wordProd (ω ++ [t]) * cs.simple t = cs.wordProd ω := by
      rw [cs.wordProd_append, cs.wordProd_singleton, mul_assoc, cs.simple_mul_simple_self,
        mul_one]
    have hd : cs.IsRightDescent (cs.wordProd (ω ++ [t])) t := by
      show cs.length (cs.wordProd (ω ++ [t]) * cs.simple t) < cs.length (cs.wordProd (ω ++ [t]))
      have h1 : cs.length (cs.wordProd (ω ++ [t])) = (ω ++ [t]).length := hω
      have h2 : cs.length (cs.wordProd ω) = ω.length := hω'
      rw [hcancel, h1, h2]
      simp
    have ht : t ∈ I := by
      by_contra hnot
      exact not_isRightDescent_of_mem_parabolic cs hmem hnot hd
    have hmem' : cs.wordProd ω ∈ parabolic cs I := by
      have h := (parabolic cs I).mul_mem hmem (simple_mem_parabolic cs ht)
      rwa [hcancel] at h
    rcases List.mem_append.mp hs with h | h
    · exact ih hω' hmem' s h
    · rw [List.mem_singleton.mp h]
      exact ht

variable {cs} in
/-- A longest element of `W_I` has every `s ∈ I` as a right descent. -/
theorem IsLongest.isRightDescent {I : Set B} {w : W} (hw : IsLongest cs I w) {i : B}
    (hi : i ∈ I) : cs.IsRightDescent w i := by
  have h1 := hw.2 (w * cs.simple i) ((parabolic cs I).mul_mem hw.1 (simple_mem_parabolic cs hi))
  show cs.length (w * cs.simple i) < cs.length w
  rcases cs.length_mul_simple w i with h | h <;> omega

/-- A finite standard parabolic subgroup has a longest element. -/
theorem exists_isLongest_of_finite {I : Set B} (h : (parabolic cs I : Set W).Finite) :
    ∃ w, IsLongest cs I w := by
  obtain ⟨w, hw, hmax⟩ := Set.exists_max_image _ (fun u : W => cs.length u) h
    ⟨1, Subgroup.one_mem _⟩
  exact ⟨w, hw, hmax⟩

/-- For `S` finite there are finitely many elements of length at most `n`. -/
theorem finite_setOf_length_le [Finite B] (n : ℕ) : {w : W | cs.length w ≤ n}.Finite := by
  refine ((List.finite_length_le B n).image cs.wordProd).subset ?_
  intro w hw
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have h1 : cs.length (cs.wordProd ω) = ω.length := hω
  exact ⟨ω, by show ω.length ≤ n; rw [← h1]; exact hw, rfl⟩

/-! ### Inversions and the roots of `W_I` -/

/-- The roots of `W_I`: the vectors `u α_i` with `u ∈ W_I` and `i ∈ I`. -/
def parabolicRoots (I : Set B) : Set (B →₀ ℝ) :=
  {γ | ∃ u ∈ parabolic cs I, ∃ i ∈ I, γ = rho cs u (simpleRoot i)}

/-- The inversions of an element of `W_I` are roots of `W_I`. -/
theorem mem_parabolicRoots_of_isInversion {I : Set B} {w : W} (hw : w ∈ parabolic cs I) :
    ∀ {γ : B →₀ ℝ}, IsInversion cs w γ → γ ∈ parabolicRoots cs I := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    intro γ hγ
    have hγi : γ = simpleRoot i := by
      by_contra hne
      have hpos := hγ.isPosRoot.refl_simpleRoot hne
      have hnonpos := hγ.nonpos
      rw [rho_simple] at hnonpos
      exact hpos.isRoot.not_nonpos_of_nonneg hpos.nonneg hnonpos
    exact ⟨1, Subgroup.one_mem _, i, hi, by rw [hγi, rho_one]⟩
  | one =>
    intro γ hγ
    have h := hγ.nonpos
    rw [rho_one] at h
    exact absurd h (hγ.isPosRoot.isRoot.not_nonpos_of_nonneg hγ.isPosRoot.nonneg)
  | mul x y hx hy ihx ihy =>
    intro γ hγ
    have hδ : IsRoot cs (rho cs y γ) := hγ.isPosRoot.isRoot.map_rho y
    by_cases hn : Nonpos (rho cs y γ)
    · exact ihy ⟨hγ.isPosRoot, hn⟩
    · have hδpos : IsPosRoot cs (rho cs y γ) := ⟨hδ, hδ.nonneg_of_not_nonpos hn⟩
      have hx' : IsInversion cs x (rho cs y γ) := ⟨hδpos, by
        have h := hγ.nonpos
        rwa [rho_mul] at h⟩
      obtain ⟨u, hu, i, hi, hui⟩ := ihx hx'
      refine ⟨y⁻¹ * u, (parabolic cs I).mul_mem ((parabolic cs I).inv_mem hy) hu, i, hi, ?_⟩
      rw [rho_mul, ← hui, rho_inv_rho]
  | inv x hx ih =>
    intro γ hγ
    have hδ : IsRoot cs (rho cs x⁻¹ γ) := hγ.isPosRoot.isRoot.map_rho _
    have hδpos : IsPosRoot cs (-(rho cs x⁻¹ γ)) := ⟨hδ.neg, hγ.nonpos.neg⟩
    have hx' : IsInversion cs x (-(rho cs x⁻¹ γ)) := ⟨hδpos, by
      show Nonpos (rho cs x (-(rho cs x⁻¹ γ)))
      rw [map_neg, rho_rho_inv]
      exact hγ.isPosRoot.nonneg.neg⟩
    obtain ⟨u, hu, i, hi, hui⟩ := ih hx'
    refine ⟨x * u * cs.simple i, (parabolic cs I).mul_mem ((parabolic cs I).mul_mem hx hu)
      (simple_mem_parabolic cs hi), i, hi, ?_⟩
    rw [rho_mul, rho_mul, rho_simple_simpleRoot, map_neg, map_neg, ← hui, map_neg, neg_neg,
      rho_rho_inv]

/-- A set of vectors which contains the simple roots `α_i`, `i ∈ I`, and is stable under the
simple reflections of `I` contains all roots of `W_I`. -/
theorem parabolicRoots_subset {I : Set B} {R : Set (B →₀ ℝ)}
    (hsimple : ∀ i ∈ I, simpleRoot i ∈ R)
    (hstable : ∀ i ∈ I, ∀ v ∈ R, rho cs (cs.simple i) v ∈ R) : parabolicRoots cs I ⊆ R := by
  have key : ∀ u ∈ parabolic cs I, ∀ v ∈ R, rho cs u v ∈ R ∧ rho cs u⁻¹ v ∈ R := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      intro v hv
      rw [cs.inv_simple]
      exact ⟨hstable i hi v hv, hstable i hi v hv⟩
    | one =>
      intro v hv
      rw [inv_one, rho_one]
      exact ⟨hv, hv⟩
    | mul x y _ _ ihx ihy =>
      intro v hv
      refine ⟨?_, ?_⟩
      · rw [rho_mul]
        exact (ihx _ (ihy v hv).1).1
      · rw [mul_inv_rev, rho_mul]
        exact (ihy _ (ihx v hv).2).2
    | inv x _ ih =>
      intro v hv
      rw [inv_inv]
      exact ⟨(ih v hv).2, (ih v hv).1⟩
  rintro γ ⟨u, hu, i, hi, rfl⟩
  exact (key u hu _ (hsimple i hi)).1

/-- If the positive roots of `W_I` are among `n` vectors, then every element of `W_I` has
length at most `n` (its inversions are positive roots of `W_I`). -/
theorem length_le_of_parabolicRoots_subset {I : Set B} {n : ℕ} (f : Fin n → B →₀ ℝ)
    (h : ∀ γ ∈ parabolicRoots cs I, IsPosRoot cs γ → γ ∈ Set.range f) {w : W}
    (hw : w ∈ parabolic cs I) : cs.length w ≤ n := by
  classical
  have hsub : {γ : B →₀ ℝ | IsInversion cs w γ} ⊆
      ((Finset.univ.image f : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) := by
    intro γ hγ
    obtain ⟨k, hk⟩ := h γ (mem_parabolicRoots_of_isInversion cs hw hγ) hγ.isPosRoot
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨k, Finset.mem_univ k, hk⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [ncard_setOf_isInversion cs _ w rfl, Set.ncard_coe_finset] at h1
  exact h1.trans (Finset.card_image_le.trans (by simp))

/-! ### Dihedral parabolic subgroups -/

/-- The products of the alternating words in `a, b` of length at most `m_{ab}` are stable under
right multiplication by `s_b`. -/
theorem alternating_mul_simple {a b : B} (hm : M a b ≠ 0) {w : W}
    (h : ∃ p ≤ M a b, w = cs.wordProd (alternatingWord a b p) ∨
      w = cs.wordProd (alternatingWord b a p)) :
    ∃ p ≤ M a b, w * cs.simple b = cs.wordProd (alternatingWord a b p) ∨
      w * cs.simple b = cs.wordProd (alternatingWord b a p) := by
  obtain ⟨p, hp, rfl | rfl⟩ := h
  · cases p with
    | zero =>
      refine ⟨1, Nat.one_le_iff_ne_zero.mpr hm, Or.inl ?_⟩
      simp [alternatingWord]
    | succ q =>
      refine ⟨q, by omega, Or.inr ?_⟩
      rw [alternatingWord_succ, cs.wordProd_concat, mul_assoc, cs.simple_mul_simple_self,
        mul_one]
  · have h1 : cs.wordProd (alternatingWord b a p) * cs.simple b =
        cs.wordProd (alternatingWord a b (p + 1)) := by
      rw [alternatingWord_succ, cs.wordProd_concat]
    rw [h1]
    by_cases hlt : p + 1 ≤ M a b
    · exact ⟨p + 1, hlt, Or.inl rfl⟩
    · have hpm : p = M a b := by omega
      have hpos : 0 < M a b := Nat.pos_of_ne_zero hm
      refine ⟨M a b - 1, by omega, Or.inr ?_⟩
      rw [cs.prod_alternatingWord_eq_prod_alternatingWord_sub a b (p + 1) (by omega),
        show M a b * 2 - (p + 1) = M a b - 1 by omega]

/-- Every element of the dihedral parabolic subgroup `W_{i,j}`, where `m_{ij}` is finite, has
length at most `m_{ij}`. -/
theorem length_le_of_mem_parabolic_pair {i j : B} (hm : M i j ≠ 0) {w : W}
    (hw : w ∈ parabolic cs {i, j}) : cs.length w ≤ M i j := by
  have key : ∀ ω : List B, (∀ t ∈ ω, t ∈ ({i, j} : Set B)) →
      ∃ p ≤ M i j, cs.wordProd ω = cs.wordProd (alternatingWord i j p) ∨
        cs.wordProd ω = cs.wordProd (alternatingWord j i p) := by
    intro ω
    induction ω using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨0, Nat.zero_le _, Or.inl (by simp [alternatingWord])⟩
    | append_singleton ω t ih =>
      intro hω
      have ih' := ih fun s hs => hω s (List.mem_append_left _ hs)
      rw [cs.wordProd_append, cs.wordProd_singleton]
      rcases hω t (by simp) with rfl | ht
      · -- `t = i`: swap the roles of `i` and `j`
        have hsym : M j t = M t j := M.symmetric j t
        obtain ⟨p, hp, h⟩ := alternating_mul_simple cs (a := j) (b := t) (by rw [hsym]; exact hm)
          (by
            obtain ⟨p, hp, h⟩ := ih'
            exact ⟨p, by rw [hsym]; exact hp, h.symm⟩)
        exact ⟨p, by rw [← hsym]; exact hp, h.symm⟩
      · rw [Set.mem_singleton_iff] at ht
        subst ht
        exact alternating_mul_simple cs hm ih'
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  obtain ⟨p, hp, h | h⟩ := key ω (mem_of_mem_reduced_word cs ω hω hw)
  · rw [h]
    exact (cs.length_wordProd_le _).trans (by rw [length_alternatingWord]; exact hp)
  · rw [h]
    exact (cs.length_wordProd_le _).trans (by rw [length_alternatingWord]; exact hp)

end LusztigBound
