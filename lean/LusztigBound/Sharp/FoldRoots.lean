/-
Fold roots (§4 of Q. Tang, *Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210):
Lemma 4.3 and Lemma 4.4.

At a fold with letter `s` and state `w` (`s w < w`) the fold root is `η = -w⁻¹ α_s ∈ N(w)`.

* Lemma 4.3: if `γ` is a boundary root of `C(w)` and `η ≠ γ`, then `r_γ η` is positive.
* Lemma 4.4: let `D` be a bound and `f_{a,y,y}` of degree `D` with `y` of minimal length. Then
  every boundary root of `C(y)` is a fold root of a path of fold weight `D` from `y` to `y`. In
  particular it has the form `-w⁻¹ α_s` for some `w` with `C(w) = C(y)`.
-/
import LusztigBound.Sharp.Paths

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u₁ v₁ w₁

variable {B : Type u₁} {W : Type v₁} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Complements of inversion sets -/

/-- A positive root which is not an inversion of `u` is mapped by `u` to a positive root. -/
theorem nonneg_rho_of_not_isInversion {u : W} {β : B →₀ ℝ} (hβ : IsPosRoot cs β)
    (h : ¬IsInversion cs u β) : Nonneg (rho cs u β) :=
  (hβ.isRoot.map_rho u).nonneg_of_not_nonpos fun hn => h ⟨hβ, hn⟩

/-- The complement of an inversion set is closed under positive combinations: if `u β₁` and
`u β₂` are nonnegative and `β₁ + β₂ = c γ` with `c > 0`, then `u γ` is nonnegative. -/
theorem nonneg_rho_of_add_eq_smul {u : W} {β₁ β₂ γ : B →₀ ℝ} {c : ℝ} (hc : 0 < c)
    (h : β₁ + β₂ = c • γ) (h₁ : Nonneg (rho cs u β₁)) (h₂ : Nonneg (rho cs u β₂)) :
    Nonneg (rho cs u γ) := by
  intro i
  have e : rho cs u β₁ + rho cs u β₂ = c • rho cs u γ := by rw [← map_add, h, map_smul]
  have e' : rho cs u β₁ i + rho cs u β₂ i = c * rho cs u γ i := by
    have := congrArg (fun v : B →₀ ℝ => v i) e
    simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using this
  have h1 := h₁ i
  have h2 := h₂ i
  by_contra hneg
  push Not at hneg
  have h3 := mul_neg_of_pos_of_neg hc hneg
  linarith

/-! ### Lemma 4.3 -/

/-- **Lemma 4.3.** Let `γ` be a boundary root of `C(w)`, and let `η = -w⁻¹ α_s` be the fold root
at a left descent `s` of `w`. If `η ≠ γ`, then `r_γ η` is a positive root. -/
theorem nonneg_refl_foldRoot {w : W} {s : B} {γ : B →₀ ℝ}
    (hγ : γ ∈ boundary cs (cone cs w)) (hs : cs.IsLeftDescent w s)
    (hne : -(rho cs w⁻¹ (simpleRoot s)) ≠ γ) :
    Nonneg (refl M γ (-(rho cs w⁻¹ (simpleRoot s)))) := by
  have hηinv : IsInversion cs w (-(rho cs w⁻¹ (simpleRoot s))) :=
    isInversion_neg_rho_inv_simpleRoot cs hs
  generalize hη : -(rho cs w⁻¹ (simpleRoot s)) = η at hne hηinv ⊢
  have hwη : rho cs w η = -simpleRoot s := by rw [← hη, map_neg, rho_rho_inv]
  have hγinv : IsInversion cs w γ := isInversion_of_mem_boundary cs hγ
  have hγpos : IsPosRoot cs γ := hγinv.isPosRoot
  have hηpos : IsPosRoot cs η := hηinv.isPosRoot
  have hγ1 : bil M γ γ = 1 := hγpos.isRoot.bil_self
  have hroot : IsRoot cs (refl M γ η) := hγpos.isRoot.map_refl hηpos.isRoot
  by_contra hnn
  have hnp : Nonpos (refl M γ η) := hroot.nonpos_of_not_nonneg hnn
  -- `B(γ, η) > 0`
  have hc : 0 < 2 * bil M γ η := by
    by_contra hle
    push Not at hle
    apply hnn
    intro i
    rw [refl_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    have h1 := hηpos.nonneg i
    have h2 := hγpos.nonneg i
    nlinarith [mul_nonneg (neg_nonneg.mpr hle) h2]
  -- `δ = -r_γ η` is a positive root, and `η + δ = 2 B(γ, η) γ`
  have hδpos : IsPosRoot cs (-(refl M γ η)) := ⟨hroot.neg, hnp.neg⟩
  have hsum : η + -(refl M γ η) = (2 * bil M γ η) • γ := by
    rw [refl_apply]
    abel
  obtain ⟨cγ, hwit⟩ := exists_witness_of_mem_boundary cs hγ
  have hw := hwit w rfl
  -- `γ ∈ N(sw)` and `η ∉ N(sw)`
  have hγsw : IsInversion cs (cs.simple s * w) γ :=
    (isInversion_simple_mul_iff cs hs).mpr ⟨hγinv, fun e => hne (by
      have h1 : rho cs w⁻¹ (rho cs w γ) = η := by rw [e, map_neg, hη]
      rwa [rho_inv_rho, eq_comm] at h1)⟩
  have hηsw : Nonneg (rho cs (cs.simple s * w) η) := by
    rw [rho_mul, hwη, map_neg, rho_simple, refl_self (bil_simpleRoot_self M s), neg_neg]
    exact nonneg_simpleRoot s
  -- `δ ∈ N(sw) ⊆ N(w)`: otherwise `γ ∉ N(sw)`
  have hδsw : IsInversion cs (cs.simple s * w) (-(refl M γ η)) := by
    by_contra hnot
    have h1 := nonneg_rho_of_not_isInversion cs hδpos hnot
    have h2 := nonneg_rho_of_add_eq_smul cs hc hsum hηsw h1
    exact (hγpos.isRoot.map_rho _).not_nonpos_of_nonneg h2 hγsw.nonpos
  have hδw : IsInversion cs w (-(refl M γ η)) := ((isInversion_simple_mul_iff cs hs).mp hδsw).1
  -- `δ ∈ Inv(c_γ)`: otherwise `γ ∉ Inv(c_γ)`
  have hδc : IsInversion cs cγ⁻¹ (-(refl M γ η)) := by
    by_contra hnot
    have h1 := nonneg_rho_of_not_isInversion cs hδpos hnot
    have hηc : ¬IsInversion cs cγ⁻¹ η := fun h => hne ((hw η).mp ⟨hηinv, h⟩)
    have h0 := nonneg_rho_of_not_isInversion cs hηpos hηc
    have h2 := nonneg_rho_of_add_eq_smul cs hc hsum h0 h1
    exact (hγpos.isRoot.map_rho _).not_nonpos_of_nonneg h2 ((hw γ).mpr rfl).2.nonpos
  -- so `δ = γ`, i.e. `r_γ η = -γ`, i.e. `η = γ`
  have hδγ : -(refl M γ η) = γ := (hw _).mp ⟨hδw, hδc⟩
  have h1 : refl M γ η = -γ := neg_eq_iff_eq_neg.mp hδγ
  have h2 := congrArg (refl M γ) h1
  rw [refl_refl hγ1, map_neg, refl_self hγ1, neg_neg] at h2
  exact hne h2

/-! ### Lemma 4.4 -/

namespace HeckeBasis

variable {cs}
variable {L : WeightFunction cs} {H : Type w₁} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  (hb : HeckeBasis cs L H)

/-- **Lemma 4.4.** Let `D` be a bound and let `f_{a,y,y}` have degree `D`, with `y` of minimal
length. Then every boundary root `γ` of `C(y)` is a fold root of a path of fold weight `D` from
`y` to `y`: there are `w` with `C(w) = C(y)` and `s ∈ S` with `w γ = -α_s`.

Otherwise multiply every state of the path on the right by `r_γ`: by Lemma 4.3 every fold
survives, so `f_{a, y r_γ, y r_γ}` has degree `D`, while `ℓ(y r_γ) = ℓ(y) - 1`. -/
theorem exists_fold_of_mem_boundary {D : ℕ} (hD : hb.IsBound D) {a y : W}
    (htop : Top (hb.structConst a y y) D)
    (hmin : ∀ a' y' : W, Top (hb.structConst a' y' y') D → cs.length y ≤ cs.length y')
    {γ : B →₀ ℝ} (hγ : γ ∈ boundary cs (cone cs y)) :
    ∃ (w : W) (s : B), cone cs w = cone cs y ∧ rho cs w γ = -simpleRoot s := by
  classical
  -- a reduced word of `a`, read from the right
  obtain ⟨ω₀, hω₀, rfl⟩ := cs.exists_isReduced a
  have hrev : ω₀.reverse.reverse = ω₀ := List.reverse_reverse ω₀
  have hred : cs.IsReduced ω₀.reverse.reverse := by rw [hrev]; exact hω₀
  have hprod : ∀ x : W, hb.lprod ω₀.reverse (hb.basis x) =
      hb.basis (cs.wordProd ω₀) * hb.basis x := fun x => by
    rw [hb.lprod_of_isReduced hred, hrev]
  have htop' : Top (hb.basis.repr (hb.lprod ω₀.reverse (hb.basis y)) y) D := by
    rw [hprod]
    exact htop
  obtain ⟨p, hletters, hpath, hend, hweight⟩ := hb.exists_isLPath_of_top ω₀.reverse y y D htop'
  have hweight' : lweight L p = D := by exact_mod_cast hweight
  by_contra hcon
  push Not at hcon
  -- the reflection along `γ`
  have hγpos : IsPosRoot cs γ := (isInversion_of_mem_boundary cs hγ).isPosRoot
  have hγ1 : bil M γ γ = 1 := hγpos.isRoot.bil_self
  obtain ⟨t, ht⟩ := hγpos.isRoot.exists_rho_eq_refl
  have htinv : ∀ v, rho cs t⁻¹ v = refl M γ v := fun v => by
    have h := rho_inv_rho cs t (refl M γ v)
    rw [ht, refl_refl hγ1] at h
    exact h
  -- every fold survives right multiplication by `r_γ`
  have hfold : ∀ (p₁ p₂ : List (B × Bool)) (s : B), p = p₁ ++ (s, true) :: p₂ →
      cs.IsLeftDescent (lend cs y p₁ * t) s := by
    intro p₁ p₂ s e
    have hcone : cone cs y = cone cs (lend cs y p₁) := by
      refine hb.cone_lend_eq hD (p₁ := p₁) (p₂ := (s, true) :: p₂) ?_ ?_ ?_
      · rw [← e, hletters]
        exact hred
      · rw [← e]
        exact hpath
      · rw [← e]
        exact hweight'
    have hpath' : IsLPath cs y (p₁ ++ (s, true) :: p₂) := e ▸ hpath
    have hdesc : cs.IsLeftDescent (lend cs y p₁) s :=
      ((isLPath_cons cs).mp ((isLPath_append cs p₁ _ y).mp hpath').2).1 rfl
    have hγw : γ ∈ boundary cs (cone cs (lend cs y p₁)) := by
      rw [← hcone]
      exact hγ
    have hne : -(rho cs (lend cs y p₁)⁻¹ (simpleRoot s)) ≠ γ := by
      intro e'
      apply hcon (lend cs y p₁) s hcone.symm
      rw [← e', map_neg, rho_rho_inv]
    have hnn := nonneg_refl_foldRoot cs hγw hdesc hne
    refine cs.isRightDescent_inv_iff.mp ?_
    rw [isRightDescent_iff_nonpos, mul_inv_rev, rho_mul, htinv]
    have h := hnn.neg
    rwa [map_neg, neg_neg] at h
  obtain ⟨hpath2, hend2⟩ := IsLPath.mul_right cs t p y hpath hfold
  -- the transformed path gives a coefficient of degree `D` at `y r_γ`
  obtain ⟨d, hd, htopd⟩ := hb.exists_top_of_isLPath p (y * t) hpath2
  rw [hletters, hend2, hend, hprod] at htopd
  have hdD : d ≤ D := htopd.le_of_degLE ((hb.isBound_iff_degLE D).mp hD _ _ _)
  have hdeq : d = D := by
    have : (lweight L p : ℤ) = D := hweight
    omega
  rw [hdeq] at htopd
  have h1 := hmin _ (y * t) htopd
  have h2 := length_mul_refl_of_mem_boundary cs hγ ht
  omega

end HeckeBasis

end LusztigBound
