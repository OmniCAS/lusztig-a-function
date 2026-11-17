/-
The Demazure product and the leading coefficients of products of the `T_s`
(Lemma 6.5 of Q. Tang, *Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210):
for `h ∈ W_J` whose support is all of `J`, some power `T_h^K` has the coefficient of `T_{w_J}`
monic of degree `K L(h) - L(w_J)`.

Reading a word `s₁ s₂ ⋯ s_n` from the left, starting at `x`, the *Demazure rule* crosses at an
ascent and stays at a descent. In the expansion of `T_{s₁} ⋯ T_{s_n}` the coefficient of `T_z`
has degree at most `∑ L(s_i) - L(z)`, and the coefficient of `v^{∑ L(s_i) - L(z)}` is `1` if `z`
is the end point of the Demazure rule and `0` otherwise.
-/
import LusztigBound.Sharp.Longest

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### The Demazure product -/

open Classical in
/-- One step of the Demazure rule: stay at a descent, cross at an ascent. -/
noncomputable def demStep (x : W) (i : B) : W :=
  if cs.IsRightDescent x i then x else x * cs.simple i

/-- The end point of the Demazure rule along the word `ω`, starting at `x`. -/
noncomputable def dem (x : W) (ω : List B) : W :=
  ω.foldl (demStep cs) x

theorem dem_nil (x : W) : dem cs x [] = x := rfl

theorem dem_cons (x : W) (i : B) (ω : List B) : dem cs x (i :: ω) = dem cs (demStep cs x i) ω :=
  rfl

theorem dem_append (x : W) (ω ω' : List B) : dem cs x (ω ++ ω') = dem cs (dem cs x ω) ω' := by
  unfold dem
  rw [List.foldl_append]

theorem dem_append_singleton (x : W) (ω : List B) (i : B) :
    dem cs x (ω ++ [i]) = demStep cs (dem cs x ω) i := by
  rw [dem_append]
  rfl

theorem demStep_of_isRightDescent {x : W} {i : B} (h : cs.IsRightDescent x i) :
    demStep cs x i = x := by
  unfold demStep
  rw [ite_eq_left h]

theorem demStep_of_not_isRightDescent {x : W} {i : B} (h : ¬cs.IsRightDescent x i) :
    demStep cs x i = x * cs.simple i := by
  unfold demStep
  rw [ite_eq_right h]

/-- After a Demazure step with the letter `s`, `s` is a right descent. -/
theorem isRightDescent_demStep (x : W) (i : B) : cs.IsRightDescent (demStep cs x i) i := by
  by_cases h : cs.IsRightDescent x i
  · rwa [demStep_of_isRightDescent cs h]
  · rw [demStep_of_not_isRightDescent cs h, cs.isRightDescent_iff_not_isRightDescent_mul,
      mul_assoc, cs.simple_mul_simple_self, mul_one]
    exact h

theorem length_le_length_demStep (x : W) (i : B) :
    cs.length x ≤ cs.length (demStep cs x i) := by
  by_cases h : cs.IsRightDescent x i
  · rw [demStep_of_isRightDescent cs h]
  · rw [demStep_of_not_isRightDescent cs h, cs.not_isRightDescent_iff.mp h]
    exact Nat.le_succ _

theorem isRightDescent_of_length_demStep_eq {x : W} {i : B}
    (h : cs.length (demStep cs x i) = cs.length x) : cs.IsRightDescent x i := by
  by_contra hd
  rw [demStep_of_not_isRightDescent cs hd, cs.not_isRightDescent_iff.mp hd] at h
  omega

/-- Along the Demazure rule the length does not decrease; if it does not increase, then every
letter of the word is a right descent of the starting point, which is also the end point. -/
theorem length_le_length_dem : ∀ (ω : List B) (x : W),
    cs.length x ≤ cs.length (dem cs x ω) ∧
      (cs.length (dem cs x ω) = cs.length x → ∀ s ∈ ω, cs.IsRightDescent x s)
  | [], x => ⟨le_refl _, fun _ s hs => by simp at hs⟩
  | i :: ω, x => by
    obtain ⟨h1, h2⟩ := length_le_length_dem ω (demStep cs x i)
    have h0 := length_le_length_demStep cs x i
    rw [dem_cons]
    refine ⟨h0.trans h1, fun heq s hs => ?_⟩
    have hi : cs.IsRightDescent x i := isRightDescent_of_length_demStep_eq cs (by omega)
    have hx : demStep cs x i = x := demStep_of_isRightDescent cs hi
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hi
    · have := h2 (by omega) s hs'
      rwa [hx] at this

theorem dem_eq_self_of_forall_isRightDescent : ∀ (ω : List B) (x : W),
    (∀ s ∈ ω, cs.IsRightDescent x s) → dem cs x ω = x
  | [], x, _ => rfl
  | i :: ω, x, h => by
    rw [dem_cons, demStep_of_isRightDescent cs (h i (by simp))]
    exact dem_eq_self_of_forall_isRightDescent ω x fun s hs => h s (by simp [hs])

theorem demStep_mem_parabolic {I : Set B} {x : W} (hx : x ∈ parabolic cs I) {i : B}
    (hi : i ∈ I) : demStep cs x i ∈ parabolic cs I := by
  by_cases h : cs.IsRightDescent x i
  · rwa [demStep_of_isRightDescent cs h]
  · rw [demStep_of_not_isRightDescent cs h]
    exact (parabolic cs I).mul_mem hx (simple_mem_parabolic cs hi)

theorem dem_mem_parabolic {I : Set B} : ∀ (ω : List B) (x : W), x ∈ parabolic cs I →
    (∀ s ∈ ω, s ∈ I) → dem cs x ω ∈ parabolic cs I
  | [], _, hx, _ => hx
  | i :: ω, x, hx, h => by
    rw [dem_cons]
    exact dem_mem_parabolic ω _ (demStep_mem_parabolic cs hx (h i (by simp)))
      fun s hs => h s (by simp [hs])

/-- For a reduced word the Demazure rule starting at `e` crosses at every letter. -/
theorem dem_one_of_isReduced (ω : List B) (hω : cs.IsReduced ω) :
    dem cs 1 ω = cs.wordProd ω := by
  induction ω using List.reverseRecOn with
  | nil => rw [dem_nil, cs.wordProd_nil]
  | append_singleton ω s ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have h1 : cs.length (cs.wordProd (ω ++ [s])) = (ω ++ [s]).length := hω
    have h2 : cs.length (cs.wordProd ω) = ω.length := hω'
    rw [cs.wordProd_append, cs.wordProd_singleton] at h1
    have hnd : ¬cs.IsRightDescent (cs.wordProd ω) s := by
      rw [cs.not_isRightDescent_iff, h1, h2]
      simp
    rw [dem_append_singleton, ih hω', demStep_of_not_isRightDescent cs hnd, cs.wordProd_append,
      cs.wordProd_singleton]

/-! ### Repeating a word -/

/-- The word `ω` repeated `K` times. -/
def repWord (K : ℕ) (ω : List B) : List B :=
  (List.replicate K ω).flatten

theorem repWord_zero (ω : List B) : repWord 0 ω = [] := rfl

theorem repWord_succ (K : ℕ) (ω : List B) : repWord (K + 1) ω = repWord K ω ++ ω := by
  unfold repWord
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]

theorem mem_repWord {K : ℕ} {ω : List B} {s : B} (h : s ∈ repWord K ω) : s ∈ ω := by
  induction K with
  | zero => simp [repWord_zero] at h
  | succ K ih =>
    rw [repWord_succ] at h
    rcases List.mem_append.mp h with h | h
    · exact ih h
    · exact h

/-- If the letters of `ω` are exactly the elements of `J` and `w` is the longest element of
`W_J`, then the Demazure rule along `ω` repeated `ℓ(w) + 1` times ends at `w`: every copy of
`ω` increases the length until `w` is reached. -/
theorem dem_repWord_eq_longest {J : Set B} {w : W} (hw : IsLongest cs J w) {ω : List B}
    (h1 : ∀ s ∈ ω, s ∈ J) (h2 : ∀ s ∈ J, s ∈ ω) :
    dem cs 1 (repWord (cs.length w + 1) ω) = w := by
  have key : ∀ i : ℕ, dem cs 1 (repWord i ω) ∈ parabolic cs J ∧
      (dem cs 1 (repWord i ω) = w ∨ i ≤ cs.length (dem cs 1 (repWord i ω))) := by
    intro i
    induction i with
    | zero =>
      rw [repWord_zero, dem_nil]
      exact ⟨Subgroup.one_mem _, Or.inr (Nat.zero_le _)⟩
    | succ i ih =>
      obtain ⟨hmem, hor⟩ := ih
      rw [repWord_succ, dem_append]
      refine ⟨dem_mem_parabolic cs ω _ hmem h1, ?_⟩
      by_cases hxw : dem cs 1 (repWord i ω) = w
      · left
        rw [hxw]
        exact dem_eq_self_of_forall_isRightDescent cs ω w fun s hs => hw.isRightDescent (h1 s hs)
      · have hi : i ≤ cs.length (dem cs 1 (repWord i ω)) := hor.resolve_left hxw
        obtain ⟨hle, heq⟩ := length_le_length_dem cs ω (dem cs 1 (repWord i ω))
        right
        by_contra hlt
        have hlen : cs.length (dem cs (dem cs 1 (repWord i ω)) ω) =
            cs.length (dem cs 1 (repWord i ω)) := by omega
        have hdesc := heq hlen
        exact hxw ((isLongest_of_forall_isRightDescent cs hmem
          fun s hs => hdesc s (h2 s hs)).eq hw)
  obtain ⟨hmem, hor⟩ := key (cs.length w + 1)
  rcases hor with h | h
  · exact h
  · have := hw.2 _ hmem
    omega

/-! ### Products of the `T_s` -/

namespace HeckeBasis

variable {cs}
variable {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  (hb : HeckeBasis cs L H)

/-- `T_{s₁} T_{s₂} ⋯ T_{s_n}` for a word `s₁ s₂ ⋯ s_n`. -/
noncomputable def wordBasis (ω : List B) : H :=
  (ω.map fun i => hb.basis (cs.simple i)).prod

theorem wordBasis_nil : hb.wordBasis [] = 1 := rfl

theorem wordBasis_append (ω ω' : List B) :
    hb.wordBasis (ω ++ ω') = hb.wordBasis ω * hb.wordBasis ω' := by
  unfold wordBasis
  rw [List.map_append, List.prod_append]

theorem wordBasis_append_singleton (ω : List B) (i : B) :
    hb.wordBasis (ω ++ [i]) = hb.wordBasis ω * hb.basis (cs.simple i) := by
  rw [wordBasis_append]
  simp [wordBasis]

/-- For a reduced word, `T_{s₁} ⋯ T_{s_n} = T_{s₁ ⋯ s_n}`. -/
theorem wordBasis_of_isReduced (ω : List B) (hω : cs.IsReduced ω) :
    hb.wordBasis ω = hb.basis (cs.wordProd ω) := by
  induction ω using List.reverseRecOn with
  | nil => rw [wordBasis_nil, cs.wordProd_nil, hb.basis_one]
  | append_singleton ω s ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have h1 : cs.length (cs.wordProd (ω ++ [s])) = (ω ++ [s]).length := hω
    have h2 : cs.length (cs.wordProd ω) = ω.length := hω'
    rw [cs.wordProd_append, cs.wordProd_singleton] at h1
    rw [wordBasis_append_singleton, ih hω', cs.wordProd_append, cs.wordProd_singleton,
      hb.basis_mul_basis]
    rw [h1, h2, cs.length_simple]
    simp

theorem wordBasis_repWord (K : ℕ) (ω : List B) :
    hb.wordBasis (repWord K ω) = hb.wordBasis ω ^ K := by
  induction K with
  | zero => rw [repWord_zero, wordBasis_nil, pow_zero]
  | succ K ih => rw [repWord_succ, wordBasis_append, ih, pow_succ]

/-- The weight `L(s₁) + ⋯ + L(s_n)` of a word. -/
def _root_.LusztigBound.WeightFunction.wordWeight (L : WeightFunction cs) (ω : List B) : ℕ :=
  (ω.map fun i => L (cs.simple i)).sum

theorem _root_.LusztigBound.WeightFunction.wordWeight_append (L : WeightFunction cs)
    (ω ω' : List B) : L.wordWeight (ω ++ ω') = L.wordWeight ω + L.wordWeight ω' := by
  unfold WeightFunction.wordWeight
  rw [List.map_append, List.sum_append]

theorem _root_.LusztigBound.WeightFunction.wordWeight_repWord (L : WeightFunction cs) (K : ℕ)
    (ω : List B) : L.wordWeight (repWord K ω) = K * L.wordWeight ω := by
  induction K with
  | zero => simp [repWord_zero, WeightFunction.wordWeight]
  | succ K ih =>
    rw [repWord_succ, L.wordWeight_append, ih]
    ring

/-- For a reduced word, `L(s₁) + ⋯ + L(s_n) = L(s₁ ⋯ s_n)`. -/
theorem _root_.LusztigBound.WeightFunction.wordWeight_of_isReduced (L : WeightFunction cs)
    (ω : List B) (hω : cs.IsReduced ω) : L.wordWeight ω = L (cs.wordProd ω) := by
  induction ω using List.reverseRecOn with
  | nil => simp [WeightFunction.wordWeight, L.map_one cs]
  | append_singleton ω s ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have h1 : cs.length (cs.wordProd (ω ++ [s])) = (ω ++ [s]).length := hω
    have h2 : cs.length (cs.wordProd ω) = ω.length := hω'
    rw [cs.wordProd_append, cs.wordProd_singleton] at h1
    rw [L.wordWeight_append, ih hω', cs.wordProd_append, cs.wordProd_singleton,
      L.map_mul_of_length_add _ _ (by rw [h1, h2, cs.length_simple]; simp)]
    simp [WeightFunction.wordWeight]

/-- **The Demazure coefficient.** In `T_{s₁} ⋯ T_{s_n}`, the coefficient of `T_z` has degree at
most `∑ L(s_i) - L(z)`, and its coefficient of `v^{∑ L(s_i) - L(z)}` is `1` if `z` is the end
point of the Demazure rule and `0` otherwise. -/
theorem coeff_wordBasis (ω : List B) : ∀ z : W,
    DegLE (hb.basis.repr (hb.wordBasis ω) z) ((L.wordWeight ω : ℤ) - (L z : ℤ)) ∧
      (hb.basis.repr (hb.wordBasis ω) z).coeff ((L.wordWeight ω : ℤ) - (L z : ℤ)) =
        @ite _ (z = dem cs 1 ω) (Classical.propDecidable _) 1 0 := by
  classical
  induction ω using List.reverseRecOn with
  | nil =>
    intro z
    rw [wordBasis_nil, ← hb.basis_one, hb.basis.repr_self, Finsupp.single_apply, dem_nil]
    by_cases hz : z = 1
    · subst hz
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [WeightFunction.wordWeight, List.map_nil, List.sum_nil, Nat.cast_zero,
        L.map_one cs, sub_zero]
      exact ⟨degLE_one, coeff_one_zero'⟩
    · rw [ite_eq_right (Ne.symm hz), ite_eq_right hz]
      exact ⟨degLE_zero _, rfl⟩
  | append_singleton ω s ih =>
    intro z
    have ha : 0 < L (cs.simple s) := L.simple_pos s
    have hwt : (L.wordWeight (ω ++ [s]) : ℤ) = (L.wordWeight ω : ℤ) + (L (cs.simple s) : ℤ) := by
      rw [L.wordWeight_append]
      simp [WeightFunction.wordWeight]
    rw [wordBasis_append_singleton, hb.repr_mul_simple, dem_append_singleton, hwt]
    obtain ⟨hzs1, hzs2⟩ := ih (z * cs.simple s)
    obtain ⟨hz1, hz2⟩ := ih z
    by_cases hd : cs.IsRightDescent z s
    · -- `zs < z`: `L(z) = L(zs) + L(s)`
      have hL : (L z : ℤ) = (L (z * cs.simple s) : ℤ) + (L (cs.simple s) : ℤ) := by
        have hlen := cs.isRightDescent_iff.mp hd
        have h := L.map_mul_of_length_add (z * cs.simple s) (cs.simple s)
          (by rw [mul_assoc, cs.simple_mul_simple_self, mul_one, cs.length_simple]; omega)
        rw [mul_assoc, cs.simple_mul_simple_self, mul_one] at h
        have h' : L.toFun z = L.toFun (z * cs.simple s) + L.toFun (cs.simple s) := h
        show ((L.toFun z : ℕ) : ℤ) = _
        rw [h']
        push_cast
        rfl
      rw [ite_eq_left hd]
      have e1 : (L.wordWeight ω : ℤ) + (L (cs.simple s) : ℤ) - (L z : ℤ) =
          (L.wordWeight ω : ℤ) - (L (z * cs.simple s) : ℤ) := by rw [hL]; ring
      have e2 : (L.wordWeight ω : ℤ) + (L (cs.simple s) : ℤ) - (L z : ℤ) =
          (L (cs.simple s) : ℤ) + ((L.wordWeight ω : ℤ) - (L z : ℤ)) := by ring
      have hterm2 := (L.monicDeg_xi s).2.mul hz1
      refine ⟨?_, ?_⟩
      · refine DegLE.add ?_ ?_
        · rw [e1]
          exact hzs1
        · rw [e2]
          exact hterm2
      · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        have c1 : (hb.basis.repr (hb.wordBasis ω) (z * cs.simple s)).coeff
            ((L.wordWeight ω : ℤ) + (L (cs.simple s) : ℤ) - (L z : ℤ)) =
            if z * cs.simple s = dem cs 1 ω then 1 else 0 := by
          rw [e1]
          exact hzs2
        have c2 : (L.xi s * hb.basis.repr (hb.wordBasis ω) z).coeff
            ((L.wordWeight ω : ℤ) + (L (cs.simple s) : ℤ) - (L z : ℤ)) =
            if z = dem cs 1 ω then 1 else 0 := by
          rw [e2, coeff_mul_top (L.monicDeg_xi s).2 hz1, (L.monicDeg_xi s).1, one_mul]
          exact hz2
        rw [c1, c2]
        -- the end point of the Demazure rule
        by_cases hzd : z = dem cs 1 ω
        · have hne : z * cs.simple s ≠ dem cs 1 ω := by
            rw [← hzd]
            intro h
            have hd' : cs.length (z * cs.simple s) < cs.length z := hd
            rw [h] at hd'
            exact lt_irrefl _ hd'
          have hdem : demStep cs (dem cs 1 ω) s = z := by
            rw [← hzd, demStep_of_isRightDescent cs hd]
          rw [ite_eq_right hne, ite_eq_left hzd, ite_eq_left hdem.symm]
          ring
        · by_cases hzsd : z * cs.simple s = dem cs 1 ω
          · have hnd : ¬cs.IsRightDescent (dem cs 1 ω) s := by
              rw [← hzsd, ← cs.isRightDescent_iff_not_isRightDescent_mul]
              exact hd
            have hdem : demStep cs (dem cs 1 ω) s = z := by
              rw [demStep_of_not_isRightDescent cs hnd, ← hzsd, mul_assoc,
                cs.simple_mul_simple_self, mul_one]
            rw [ite_eq_left hzsd, ite_eq_right hzd, ite_eq_left hdem.symm]
            ring
          · have hdem : z ≠ demStep cs (dem cs 1 ω) s := by
              intro h
              by_cases hdd : cs.IsRightDescent (dem cs 1 ω) s
              · rw [demStep_of_isRightDescent cs hdd] at h
                exact hzd h
              · rw [demStep_of_not_isRightDescent cs hdd] at h
                apply hzsd
                rw [h, mul_assoc, cs.simple_mul_simple_self, mul_one]
            rw [ite_eq_right hzsd, ite_eq_right hzd, ite_eq_right hdem]
            ring
    · -- `zs > z`: `L(zs) = L(z) + L(s)`
      have hL : (L (z * cs.simple s) : ℤ) = (L z : ℤ) + (L (cs.simple s) : ℤ) := by
        have h := L.map_mul_of_length_add z (cs.simple s)
          (by rw [cs.not_isRightDescent_iff.mp hd, cs.length_simple])
        have h' : L.toFun (z * cs.simple s) = L.toFun z + L.toFun (cs.simple s) := h
        show ((L.toFun (z * cs.simple s) : ℕ) : ℤ) = _
        rw [h']
        push_cast
        rfl
      rw [ite_eq_right hd, add_zero]
      have hdem : z ≠ demStep cs (dem cs 1 ω) s := by
        intro h
        exact hd (h ▸ isRightDescent_demStep cs (dem cs 1 ω) s)
      rw [ite_eq_right hdem]
      have hlt : (L.wordWeight ω : ℤ) - (L (z * cs.simple s) : ℤ) <
          (L.wordWeight ω : ℤ) + (L (cs.simple s) : ℤ) - (L z : ℤ) := by
        rw [hL]
        have : (0 : ℤ) < (L (cs.simple s) : ℤ) := by exact_mod_cast ha
        omega
      exact ⟨hzs1.mono hlt.le, hzs1 _ hlt⟩

/-- **Lemma 6.5.** Let `w` be the longest element of `W_J` and let `h ∈ W_J` have support `J`:
the letters of a reduced word `ω` of `h` are exactly the elements of `J`. Then, for
`K = ℓ(w) + 1`, the coefficient of `T_w` in `T_h^K` is monic of degree `K L(h) - L(w)`. -/
theorem monicDeg_repr_basis_pow {J : Set B} {w : W} (hw : IsLongest cs J w) {ω : List B}
    (hω : cs.IsReduced ω) (h1 : ∀ s ∈ ω, s ∈ J) (h2 : ∀ s ∈ J, s ∈ ω) :
    MonicDeg (hb.basis.repr (hb.basis (cs.wordProd ω) ^ (cs.length w + 1)) w)
      (((cs.length w + 1 : ℕ) : ℤ) * (L (cs.wordProd ω) : ℤ) - (L w : ℤ)) := by
  classical
  obtain ⟨hdeg, hcoeff⟩ := hb.coeff_wordBasis (repWord (cs.length w + 1) ω) w
  rw [hb.wordBasis_repWord, hb.wordBasis_of_isReduced ω hω, L.wordWeight_repWord,
    L.wordWeight_of_isReduced ω hω] at hdeg hcoeff
  rw [dem_repWord_eq_longest cs hw h1 h2] at hcoeff
  push_cast at hdeg hcoeff ⊢
  refine ⟨?_, hdeg⟩
  rw [hcoeff]
  simp

end HeckeBasis

end LusztigBound
