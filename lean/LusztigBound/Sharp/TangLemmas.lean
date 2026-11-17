/-
Lemma 4.5, Lemma 5.2 and the existence part of Lemma 5.3 of Q. Tang, *Lusztig's sharp bound for
Hecke algebras*, hexagon:2611.00210.

These lemmas are used in the paper for Proposition 4.6 and Theorem 5.4. The formalization of the
sharp bound does not need them (see `Sharp/Simple.lean` and `Sharp/Boundary.lean`); they are
proved here so that the corresponding statements of the paper are checked as well.

* **Lemma 4.5** (`exists_inversion_eq_of_subgroup`): for a subgroup `R` of `W` and `w ∈ W` there is
  `h ∈ R` with `N(w) ∩ Ψ⁺_R = N(h) ∩ Ψ⁺_R`. The proof is the paper's: `q` of minimal length in
  `w R` maps `Ψ⁺_R` to positive roots, and `h = q⁻¹ w` permutes `Ψ⁺_R ∪ -Ψ⁺_R`. Here `R` can be
  any subgroup.
* **Lemma 5.2** (`isSuffix_of_isSuffix_longest`): the paper proves it with a gallery and the Bruhat
  subword property. Here it is proved with inversion sets: `d ≼ x` iff `N(d) ⊆ N(x)`; for `d`
  minimal in `d W_J` and `p ∈ W_J`, `d ≼ q p` iff `p N(d) ⊆ N(q)`; and this property passes from
  `p` to `t p` for every left descent `t ∈ J` of `p`. Starting from `p = w_J`, every `k ∈ W_J` is
  reached by removing left letters.
* **Lemma 5.3, existence part** (`exists_suffix_factorization`): the shortening induction of the
  paper. The assertion that `z` is the *greatest* common additive right suffix of `q W_J` is not
  formalized: the paper proves it with joins in the weak order.
-/
import LusztigBound.Sharp.Boundary

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem simpleRoot_injective : Function.Injective (simpleRoot : B → B →₀ ℝ) := by
  intro i j h
  by_contra hne
  have h1 := congrArg (fun v : B →₀ ℝ => v j) h
  simp only [simpleRoot_apply_self, simpleRoot_apply_of_ne hne] at h1
  exact zero_ne_one h1

/-! ### Lemma 4.5 -/

/-- **Tang, Lemma 4.5.** For a subgroup `R` of `W` and `w ∈ W` there is `h ∈ R` such that, on the
positive roots `Ψ⁺_R` of `R`, the inversions of `w` and of `h` agree: `N(w) ∩ Ψ⁺_R` is the inversion
set `N_R(h)` of `h` in `R`. -/
theorem exists_inversion_eq_of_subgroup (R : Subgroup W) (w : W) :
    ∃ h ∈ R, ∀ β ∈ reflectionRoots cs R, (IsInversion cs w β ↔ IsInversion cs h β) := by
  classical
  -- an element `q = w r₀` of minimal length in the coset `w R`
  have hex : ∃ n : ℕ, ∃ r ∈ R, cs.length (w * r) = n := ⟨_, 1, R.one_mem, rfl⟩
  obtain ⟨r₀, hr₀, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ r ∈ R, cs.length (w * r₀) ≤ cs.length (w * r) := by
    intro r hr
    rw [hlen]
    exact Nat.find_min' hex ⟨r, hr, rfl⟩
  -- `q` maps `Ψ⁺_R` to positive roots: otherwise `q r_β` is shorter
  have hqpos : ∀ β ∈ reflectionRoots cs R, Nonneg (rho cs (w * r₀) β) := by
    rintro β ⟨hβ, t, ht, hrt⟩
    by_contra hnn
    have hnp : Nonpos (rho cs (w * r₀) β) := (hβ.isRoot.map_rho _).nonpos_of_not_nonneg hnn
    have hlt := (length_mul_refl_lt_iff cs hβ hrt (w * r₀)).mpr hnp
    have h2 := hmin (r₀ * t) (R.mul_mem hr₀ ht)
    rw [← mul_assoc] at h2
    omega
  refine ⟨r₀⁻¹, R.inv_mem hr₀, fun β hβR => ?_⟩
  obtain ⟨hβ, t, ht, hrt⟩ := hβR
  have hw : ∀ v, rho cs w v = rho cs (w * r₀) (rho cs r₀⁻¹ v) := fun v => by
    rw [← rho_mul, mul_assoc, mul_inv_cancel, mul_one]
  have hroot : IsRoot cs (rho cs r₀⁻¹ β) := hβ.isRoot.map_rho _
  -- the reflection in `h β` is `h t h⁻¹ ∈ R`
  have hrefl : rho cs (r₀⁻¹ * t * r₀) = refl M (rho cs r₀⁻¹ β) := by
    have h0 := rho_mul_refl_mul_rho_inv cs r₀⁻¹ β
    rw [inv_inv] at h0
    rw [map_mul, map_mul, hrt]
    exact h0
  have hmemR : r₀⁻¹ * t * r₀ ∈ R := R.mul_mem (R.mul_mem (R.inv_mem hr₀) ht) hr₀
  rcases hroot.nonneg_or_nonpos with hnn | hnp
  · -- `h β ∈ Ψ⁺_R`, so `w β = q (h β)` is positive
    have hmem : rho cs r₀⁻¹ β ∈ reflectionRoots cs R := ⟨⟨hroot, hnn⟩, _, hmemR, hrefl⟩
    have h1 : Nonneg (rho cs w β) := by rw [hw]; exact hqpos _ hmem
    constructor
    · intro hinv
      exact absurd hinv.nonpos ((hβ.isRoot.map_rho w).not_nonpos_of_nonneg h1)
    · intro hinv
      exact absurd hinv.nonpos (hroot.not_nonpos_of_nonneg hnn)
  · -- `-h β ∈ Ψ⁺_R`, so `w β = -q(-h β)` is negative
    have hmem : -rho cs r₀⁻¹ β ∈ reflectionRoots cs R :=
      ⟨⟨hroot.neg, hnp.neg⟩, _, hmemR, by rw [refl_neg]; exact hrefl⟩
    have h2 := hqpos _ hmem
    rw [map_neg] at h2
    have h3 : Nonpos (rho cs w β) := by
      rw [hw]
      have h4 := h2.neg
      rwa [neg_neg] at h4
    exact ⟨fun _ => ⟨hβ, hnp⟩, fun _ => ⟨hβ, h3⟩⟩

/-! ### Additive right suffixes and inversion sets -/

/-- `d ≼ x` iff `N(d) ⊆ N(x)`. -/
theorem isSuffix_iff {d x : W} :
    IsSuffix cs d x ↔ ∀ β : B →₀ ℝ, IsInversion cs d β → IsInversion cs x β := by
  have e : IsSuffix cs d x ↔ d ∈ cone cs (x * d⁻¹) := by
    rw [mem_cone, inv_mul_cancel_right]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [e, mem_cone_iff]
  constructor
  · intro h β hβ
    -- `γ = -d β` is a positive root inverted by `d⁻¹`
    have hγ : IsPosRoot cs (-rho cs d β) :=
      ⟨(hβ.isPosRoot.isRoot.map_rho d).neg, hβ.nonpos.neg⟩
    have hγinv : IsInversion cs d⁻¹ (-rho cs d β) := by
      refine ⟨hγ, ?_⟩
      show Nonpos (rho cs d⁻¹ (-rho cs d β))
      rw [map_neg, rho_inv_rho]
      exact hβ.isPosRoot.nonneg.neg
    refine ⟨hβ.isPosRoot, ?_⟩
    by_contra hxn
    have hxnn : Nonneg (rho cs x β) :=
      ((hβ.isPosRoot.isRoot.map_rho x).nonneg_or_nonpos).resolve_right hxn
    have hinv : IsInversion cs (x * d⁻¹) (-rho cs d β) := by
      refine ⟨hγ, ?_⟩
      show Nonpos (rho cs (x * d⁻¹) (-rho cs d β))
      rw [map_neg, rho_mul, rho_inv_rho]
      exact hxnn.neg
    exact h _ hinv hγinv
  · intro hN γ h1 h2
    have hβ : IsInversion cs d (-rho cs d⁻¹ γ) := by
      refine ⟨⟨(h2.isPosRoot.isRoot.map_rho _).neg, h2.nonpos.neg⟩, ?_⟩
      show Nonpos (rho cs d (-rho cs d⁻¹ γ))
      rw [map_neg, rho_rho_inv]
      exact h2.isPosRoot.nonneg.neg
    have hx := (hN _ hβ).nonpos
    have hnn : Nonneg (rho cs x (-rho cs d⁻¹ γ)) := by
      rw [map_neg, ← rho_mul]
      exact h1.nonpos.neg
    exact ((h2.isPosRoot.isRoot.map_rho _).neg.map_rho x).not_nonpos_of_nonneg hnn hx

/-! ### Lemma 5.2 -/

/-- If `d` has no right descent in `J` and `p ∈ W_J`, then `p` maps `N(d)` to positive roots. -/
theorem nonneg_rho_of_isInversion_of_minimal {J : Set B} {d p : W}
    (hd : ∀ i ∈ J, ¬cs.IsRightDescent d i) (hp : p ∈ parabolic cs J) {β : B →₀ ℝ}
    (hβ : IsInversion cs d β) : Nonneg (rho cs p β) := by
  by_contra hnn
  have hinv : IsInversion cs p β :=
    ⟨hβ.isPosRoot, (hβ.isPosRoot.isRoot.map_rho p).nonpos_of_not_nonneg hnn⟩
  have hβJ := mem_parabolicRoots_of_isInversion cs hp hinv
  have h1 := nonneg_rho_of_forall_not_isRightDescent cs hd hβJ hβ.isPosRoot
  exact (hβ.isPosRoot.isRoot.map_rho d).not_nonpos_of_nonneg h1 hβ.nonpos

/-- For `d` minimal in `d W_J` and `p ∈ W_J`: `d ≼ q p` iff `p N(d) ⊆ N(q)`. -/
theorem isSuffix_mul_iff {J : Set B} {d q p : W} (hd : ∀ i ∈ J, ¬cs.IsRightDescent d i)
    (hp : p ∈ parabolic cs J) :
    IsSuffix cs d (q * p) ↔ ∀ β, IsInversion cs d β → IsInversion cs q (rho cs p β) := by
  rw [isSuffix_iff]
  constructor
  · intro h β hβ
    refine ⟨⟨hβ.isPosRoot.isRoot.map_rho p, nonneg_rho_of_isInversion_of_minimal cs hd hp hβ⟩, ?_⟩
    have h1 := (h β hβ).nonpos
    rw [rho_mul] at h1
    exact h1
  · intro h β hβ
    refine ⟨hβ.isPosRoot, ?_⟩
    show Nonpos (rho cs (q * p) β)
    rw [rho_mul]
    exact (h β hβ).nonpos

/-- The step of Lemma 5.2: if `p N(d) ⊆ N(q)` and `t ∈ J` is a left descent of `p`, then
`(t p) N(d) ⊆ N(q)`. Let `γ = p β`. If `(γ, α_t) ≥ 0`, then `q (t γ) = q γ - 2(γ, α_t) q α_t` is
negative. Otherwise `β' = p⁻¹ t p β = β - 2(γ, α_t) p⁻¹ α_t` lies in `N(d)` (because `-p⁻¹ α_t` is
a positive root of `W_J`), and `p β' = t γ`. -/
theorem forall_isInversion_simple_mul {J : Set B} {d q p : W}
    (hd : ∀ i ∈ J, ¬cs.IsRightDescent d i) (hq : ∀ i ∈ J, ¬cs.IsRightDescent q i)
    (hp : p ∈ parabolic cs J) {t : B} (ht : t ∈ J) (hdesc : cs.IsRightDescent p⁻¹ t)
    (h : ∀ β, IsInversion cs d β → IsInversion cs q (rho cs p β)) :
    ∀ β, IsInversion cs d β → IsInversion cs q (rho cs (cs.simple t * p) β) := by
  intro β hβ
  have hγ := h β hβ
  have htp : cs.simple t * p ∈ parabolic cs J :=
    (parabolic cs J).mul_mem (simple_mem_parabolic cs ht) hp
  refine ⟨⟨hβ.isPosRoot.isRoot.map_rho _, nonneg_rho_of_isInversion_of_minimal cs hd htp hβ⟩, ?_⟩
  show Nonpos (rho cs q (rho cs (cs.simple t * p) β))
  have hqt : Nonneg (rho cs q (simpleRoot t)) := nonneg_rho_simpleRoot cs (hq t ht)
  have heq : rho cs (cs.simple t * p) β =
      rho cs p β - (2 * bil M (simpleRoot t) (rho cs p β)) • simpleRoot t := by
    rw [rho_mul, rho_simple, refl_apply]
  by_cases hb : 0 ≤ bil M (simpleRoot t) (rho cs p β)
  · rw [heq, map_sub, map_smul]
    intro i
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h1 := hγ.nonpos i
    have h2 := hqt i
    nlinarith
  · have hb' : bil M (simpleRoot t) (rho cs p β) < 0 := lt_of_not_ge hb
    have hp' : p⁻¹ * cs.simple t * p ∈ parabolic cs J :=
      (parabolic cs J).mul_mem ((parabolic cs J).mul_mem ((parabolic cs J).inv_mem hp)
        (simple_mem_parabolic cs ht)) hp
    have hδ : Nonneg (rho cs d (-rho cs p⁻¹ (simpleRoot t))) := by
      apply nonneg_rho_of_forall_not_isRightDescent cs hd
      · exact neg_mem_parabolicRoots cs (rho_mem_parabolicRoots cs ((parabolic cs J).inv_mem hp)
          (simpleRoot_mem_parabolicRoots cs ht))
      · exact ⟨((isRoot_simpleRoot cs t).map_rho _).neg, (nonpos_rho_simpleRoot cs hdesc).neg⟩
    have e : rho cs (p⁻¹ * cs.simple t * p) β =
        β - (2 * bil M (simpleRoot t) (rho cs p β)) • rho cs p⁻¹ (simpleRoot t) := by
      rw [rho_mul, rho_mul, rho_simple, refl_apply, map_sub, map_smul, rho_inv_rho]
    have hβ' : IsInversion cs d (rho cs (p⁻¹ * cs.simple t * p) β) := by
      refine ⟨⟨hβ.isPosRoot.isRoot.map_rho _,
        nonneg_rho_of_isInversion_of_minimal cs hd hp' hβ⟩, ?_⟩
      show Nonpos (rho cs d (rho cs (p⁻¹ * cs.simple t * p) β))
      rw [e, map_sub, map_smul]
      intro i
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h1 := hβ.nonpos i
      have h2 := hδ i
      rw [map_neg, Finsupp.coe_neg, Pi.neg_apply] at h2
      nlinarith
    have hres := (h _ hβ').nonpos
    have e2 : rho cs p (rho cs (p⁻¹ * cs.simple t * p) β) = rho cs (cs.simple t * p) β := by
      rw [← rho_mul]
      congr 2
      group
    rw [e2] at hres
    exact hres

/-- **Tang, Lemma 5.2.** Let `W_J` be finite with longest element `w_J`, and let `q` be minimal in
`q W_J`. If `d` is an additive right suffix of `q w_J` and of every `q s w_J`, `s ∈ J`, then it is
an additive right suffix of every element of `q W_J`. -/
theorem isSuffix_of_isSuffix_longest {J : Set B} {wJ q d : W} (hwJ : IsLongest cs J wJ)
    (hq : ∀ i ∈ J, ¬cs.IsRightDescent q i) (h1 : IsSuffix cs d (q * wJ))
    (h2 : ∀ i ∈ J, IsSuffix cs d (q * cs.simple i * wJ)) :
    ∀ k ∈ parabolic cs J, IsSuffix cs d (q * k) := by
  -- `d` is minimal in `d W_J`: `q w_J s_i = q s_j w_J` does not invert `α_i`
  have hd : ∀ i ∈ J, ¬cs.IsRightDescent d i := by
    intro i hi hdi
    obtain ⟨j, hj, e⟩ := hwJ.exists_rho_simpleRoot hi
    have h3 : wJ * cs.simple i * wJ⁻¹ = cs.simple j :=
      rho_injective cs (by rw [rho_conj_simple, e, refl_neg, rho_simple])
    have hsj : cs.simple j * wJ = wJ * cs.simple i := by
      rw [← h3, hwJ.inv_eq, mul_assoc, hwJ.mul_self, mul_one]
    have hs := h2 j hj
    rw [mul_assoc, hsj, ← mul_assoc] at hs
    have hinv := (isSuffix_iff cs).mp hs (simpleRoot i) (isInversion_simpleRoot_iff.mpr hdi)
    have hnn : Nonneg (rho cs (q * wJ * cs.simple i) (simpleRoot i)) := by
      rw [rho_mul, rho_simple_simpleRoot, map_neg, rho_mul, e, map_neg, neg_neg]
      exact nonneg_rho_simpleRoot cs (hq j hj)
    exact ((isRoot_simpleRoot cs i).map_rho _).not_nonpos_of_nonneg hnn hinv.nonpos
  -- from `w_J` down to any `k ∈ W_J`, removing left letters
  have P : ∀ n : ℕ, ∀ k ∈ parabolic cs J, cs.length wJ = cs.length k + n →
      ∀ β, IsInversion cs d β → IsInversion cs q (rho cs k β) := by
    intro n
    induction n with
    | zero =>
      intro k hk hlen
      have hk' : IsLongest cs J k := ⟨hk, fun u hu => (hwJ.2 u hu).trans (by omega)⟩
      rw [hk'.eq hwJ]
      exact (isSuffix_mul_iff cs hd hwJ.1).mp h1
    | succ n ih =>
      intro k hk hlen
      have hex : ∃ t ∈ J, ¬cs.IsRightDescent k⁻¹ t := by
        by_contra hall
        push Not at hall
        have h4 := length_le_of_forall_isRightDescent cs hall hwJ.1
        rw [cs.length_inv] at h4
        omega
      obtain ⟨t, ht, hnt⟩ := hex
      have hk' : cs.simple t * k ∈ parabolic cs J :=
        (parabolic cs J).mul_mem (simple_mem_parabolic cs ht) hk
      have h3 := cs.not_isRightDescent_iff.mp hnt
      have hlen' : cs.length (cs.simple t * k) = cs.length k + 1 := by
        have e : (cs.simple t * k)⁻¹ = k⁻¹ * cs.simple t := by rw [mul_inv_rev, cs.inv_simple]
        rw [← cs.length_inv (cs.simple t * k), e, h3, cs.length_inv]
      have hP := ih (cs.simple t * k) hk' (by omega)
      have hdesc : cs.IsRightDescent (cs.simple t * k)⁻¹ t := by
        rw [mul_inv_rev, cs.inv_simple]
        apply cs.isRightDescent_iff.mpr
        rw [mul_assoc, cs.simple_mul_simple_self, mul_one, h3]
      have h5 := forall_isInversion_simple_mul cs hd hq hk' ht hdesc hP
      rwa [← mul_assoc, cs.simple_mul_simple_self, one_mul] at h5
  intro k hk
  apply (isSuffix_mul_iff cs hd hk).mpr
  have hle := hwJ.2 k hk
  exact P (cs.length wJ - cs.length k) k hk (by omega)

/-! ### Lemma 5.3, existence part -/

/-- The shortening induction of Lemma 5.3, on `ℓ(q)`. If `q W_J` has a common simple right
descent `t`, then `t ∉ J`, `W_I` is finite for `I = J ∪ {t}`, `q w_J = r w_I` with `r` minimal in
`r W_I`, and with `u = w_I w_J` (which maps `Π_J` onto `Π_{J'}`), `q = r u`, `q k = r (u k u⁻¹) u`,
and `ℓ(r) < ℓ(q)`. Otherwise stop with `p = q`, `z = e`. -/
theorem exists_suffix_factorization_aux [Finite B] : ∀ (n : ℕ) (J : Set B) (q : W),
    cs.length q = n → (parabolic cs J : Set W).Finite → (∀ i ∈ J, ¬cs.IsRightDescent q i) →
    ∃ (K : Set B) (p z : W), (parabolic cs K : Set W).Finite ∧
      (∀ i ∈ J, ∃ j ∈ K, rho cs z (simpleRoot i) = simpleRoot j) ∧
      (∀ j ∈ K, ∃ i ∈ J, rho cs z (simpleRoot i) = simpleRoot j) ∧
      (∀ j ∈ K, ¬cs.IsRightDescent p j) ∧
      (¬∃ s : B, ∀ k ∈ parabolic cs K, cs.IsRightDescent (p * k) s) ∧
      ∀ k ∈ parabolic cs J, z * k * z⁻¹ ∈ parabolic cs K ∧ q * k = p * (z * k * z⁻¹) * z ∧
        cs.length (z * k * z⁻¹) = cs.length k ∧
        cs.length (q * k) = cs.length p + cs.length k + cs.length z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J q hqn hJ hq
  by_cases hc : ∃ s : B, ∀ k ∈ parabolic cs J, cs.IsRightDescent (q * k) s
  swap
  · refine ⟨J, q, 1, hJ, fun i hi => ⟨i, hi, by rw [rho_one]⟩,
      fun j hj => ⟨j, hj, by rw [rho_one]⟩, hq, hc, fun k hk => ?_⟩
    simp only [one_mul, inv_one, mul_one, cs.length_one, add_zero]
    exact ⟨hk, trivial, trivial, length_mul_of_forall_not_isRightDescent cs hq hk⟩
  obtain ⟨t, ht⟩ := hc
  have htJ : t ∉ J := fun h => hq t h (by simpa using ht 1 (parabolic cs J).one_mem)
  obtain ⟨wJ, hwJ⟩ := exists_isLongest_of_finite cs hJ
  have hdescJ : ∀ i ∈ J, cs.IsRightDescent (q * wJ) i := by
    intro i hi
    have hmem : wJ * cs.simple i ∈ parabolic cs J :=
      (parabolic cs J).mul_mem hwJ.1 (simple_mem_parabolic cs hi)
    have l1 := length_mul_of_forall_not_isRightDescent cs hq hmem
    have l2 := length_mul_of_forall_not_isRightDescent cs hq hwJ.1
    have l3 : cs.length (wJ * cs.simple i) < cs.length wJ := hwJ.isRightDescent hi
    show cs.length (q * wJ * cs.simple i) < cs.length (q * wJ)
    rw [mul_assoc]
    omega
  obtain ⟨I, hIdef⟩ : ∃ I : Set B, ∀ i, i ∈ I ↔ i = t ∨ i ∈ J :=
    ⟨insert t J, fun _ => Set.mem_insert_iff⟩
  have hJI : J ⊆ I := fun i hi => (hIdef i).mpr (Or.inr hi)
  have htI : t ∈ I := (hIdef t).mpr (Or.inl rfl)
  have hdescI : ∀ i ∈ I, cs.IsRightDescent (q * wJ) i := by
    intro i hi
    rcases (hIdef i).mp hi with rfl | hiJ
    · exact ht wJ hwJ.1
    · exact hdescJ i hiJ
  have hI : (parabolic cs I : Set W).Finite := finite_parabolic_of_forall_isRightDescent cs hdescI
  obtain ⟨wI, hwI⟩ := exists_isLongest_of_finite cs hI
  have hwJI : wJ ∈ parabolic cs I := parabolic_mono cs hJI hwJ.1
  have huI : wI * wJ ∈ parabolic cs I := (parabolic cs I).mul_mem hwI.1 hwJI
  have hr : ∀ i ∈ I, ¬cs.IsRightDescent (q * wJ * wI) i := fun i hi =>
    not_isRightDescent_mul_longest cs hdescI hwI hi
  have hqru : q = q * wJ * wI * (wI * wJ) := by
    have e : q * wJ * wI * (wI * wJ) = q * wJ * (wI * wI) * wJ := by simp only [mul_assoc]
    rw [e, hwI.mul_self, mul_one, mul_assoc, hwJ.mul_self, mul_one]
  have lq : cs.length q = cs.length (q * wJ * wI) + cs.length (wI * wJ) := by
    conv_lhs => rw [hqru]
    exact length_mul_of_forall_not_isRightDescent cs hr huI
  have l5 := hwI.length_mul hwJI
  have l7 : cs.length wJ < cs.length wI := by
    refine lt_of_le_of_ne (hwI.2 wJ hwJI) fun heq => ?_
    have hlong : IsLongest cs I wJ := ⟨hwJI, fun k hk => (hwI.2 k hk).trans heq.ge⟩
    exact not_isRightDescent_of_mem_parabolic cs hwJ.1 htJ (hlong.isRightDescent htI)
  have hlt : cs.length (q * wJ * wI) < n := by omega
  -- `u = w_I w_J` maps `Π_J` into `Π_I` (opposition, twice)
  have hu : ∀ i ∈ J, ∃ i' ∈ I, rho cs (wI * wJ) (simpleRoot i) = simpleRoot i' := by
    intro i hi
    obtain ⟨i₁, hi₁, e₁⟩ := hwJ.exists_rho_simpleRoot hi
    obtain ⟨i', hi', e'⟩ := hwI.exists_rho_simpleRoot (hJI hi₁)
    exact ⟨i', hi', by rw [rho_mul, e₁, map_neg, e', neg_neg]⟩
  obtain ⟨J', hJ'def⟩ : ∃ J' : Set B,
      ∀ j, j ∈ J' ↔ ∃ i ∈ J, rho cs (wI * wJ) (simpleRoot i) = simpleRoot j :=
    ⟨_, fun _ => Iff.rfl⟩
  have hJ'I : J' ⊆ I := by
    intro j hj
    obtain ⟨i, hi, e⟩ := (hJ'def j).mp hj
    obtain ⟨i', hi', e'⟩ := hu i hi
    rw [simpleRoot_injective (e.symm.trans e')]
    exact hi'
  have hJ' : (parabolic cs J' : Set W).Finite := hI.subset (parabolic_mono cs hJ'I)
  have hr' : ∀ j ∈ J', ¬cs.IsRightDescent (q * wJ * wI) j := fun j hj => hr j (hJ'I hj)
  obtain ⟨K, p, z₁, hK, hzJ, hzK, hpK, hterm, hfac⟩ := ih _ hlt J' (q * wJ * wI) rfl hJ' hr'
  -- `u` is minimal in `u W_J`, `u⁻¹` is minimal in `u⁻¹ W_{J'}`
  have hu_min : ∀ i ∈ J, ¬cs.IsRightDescent (wI * wJ) i := by
    intro i hi
    obtain ⟨i', -, e⟩ := hu i hi
    rw [not_isRightDescent_iff_nonneg, e]
    exact nonneg_simpleRoot i'
  have hu_inv : ∀ j ∈ J', ¬cs.IsRightDescent (wI * wJ)⁻¹ j := by
    intro j hj
    obtain ⟨i, -, e⟩ := (hJ'def j).mp hj
    rw [not_isRightDescent_iff_nonneg, ← e, rho_inv_rho]
    exact nonneg_simpleRoot i
  -- conjugation by `u` maps `W_J` into `W_{J'}`, preserving lengths
  have hconj : ∀ k ∈ parabolic cs J, (wI * wJ) * k * (wI * wJ)⁻¹ ∈ parabolic cs J' := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨i', -, e⟩ := hu i hi
      have h1 : (wI * wJ) * cs.simple i * (wI * wJ)⁻¹ = cs.simple i' :=
        rho_injective cs (by rw [rho_conj_simple, e, rho_simple])
      rw [h1]
      exact simple_mem_parabolic cs ((hJ'def i').mpr ⟨i, hi, e⟩)
    | one => simp
    | mul x y _ _ hx hy =>
      have h1 : (wI * wJ) * (x * y) * (wI * wJ)⁻¹ =
          ((wI * wJ) * x * (wI * wJ)⁻¹) * ((wI * wJ) * y * (wI * wJ)⁻¹) := by group
      rw [h1]
      exact (parabolic cs J').mul_mem hx hy
    | inv x _ hx =>
      have h1 : (wI * wJ) * x⁻¹ * (wI * wJ)⁻¹ = ((wI * wJ) * x * (wI * wJ)⁻¹)⁻¹ := by group
      rw [h1]
      exact (parabolic cs J').inv_mem hx
  have hlenconj : ∀ k ∈ parabolic cs J,
      cs.length ((wI * wJ) * k * (wI * wJ)⁻¹) = cs.length k := by
    intro k hk
    have a1 := length_mul_of_forall_not_isRightDescent cs hu_min hk
    have a2 := length_mul_of_forall_not_isRightDescent cs hu_inv
      ((parabolic cs J').inv_mem (hconj k hk))
    have e : (wI * wJ)⁻¹ * ((wI * wJ) * k * (wI * wJ)⁻¹)⁻¹ = ((wI * wJ) * k)⁻¹ := by group
    rw [e, cs.length_inv, cs.length_inv, cs.length_inv] at a2
    omega
  -- `r = p z₁`, and the lengths add in `q = p (z₁ u)`
  obtain ⟨-, hr1, -, hl1⟩ := hfac 1 (parabolic cs J').one_mem
  simp only [mul_one, mul_inv_cancel, cs.length_one, add_zero] at hr1 hl1
  have hqz : p * (z₁ * (wI * wJ)) = q := by rw [← mul_assoc, ← hr1, ← hqru]
  have b1 := cs.length_mul_le z₁ (wI * wJ)
  have b2 := cs.length_mul_le p (z₁ * (wI * wJ))
  rw [hqz] at b2
  refine ⟨K, p, z₁ * (wI * wJ), hK, ?_, ?_, hpK, hterm, fun k hk => ?_⟩
  · intro i hi
    obtain ⟨i', -, e⟩ := hu i hi
    obtain ⟨j, hj, e2⟩ := hzJ i' ((hJ'def i').mpr ⟨i, hi, e⟩)
    exact ⟨j, hj, by rw [rho_mul, e, e2]⟩
  · intro j hj
    obtain ⟨i', hi', e2⟩ := hzK j hj
    obtain ⟨i, hi, e⟩ := (hJ'def i').mp hi'
    exact ⟨i, hi, by rw [rho_mul, e, e2]⟩
  · obtain ⟨hmK, hfk, hlk, -⟩ := hfac _ (hconj k hk)
    have ez : z₁ * (wI * wJ) * k * (z₁ * (wI * wJ))⁻¹ =
        z₁ * ((wI * wJ) * k * (wI * wJ)⁻¹) * z₁⁻¹ := by group
    refine ⟨by rw [ez]; exact hmK, ?_, by rw [ez, hlk, hlenconj k hk], ?_⟩
    · calc q * k = q * wJ * wI * (wI * wJ) * k := by rw [← hqru]
        _ = q * wJ * wI * ((wI * wJ) * k * (wI * wJ)⁻¹) * (wI * wJ) := by group
        _ = p * (z₁ * ((wI * wJ) * k * (wI * wJ)⁻¹) * z₁⁻¹) * z₁ * (wI * wJ) := by rw [hfk]
        _ = p * (z₁ * (wI * wJ) * k * (z₁ * (wI * wJ))⁻¹) * (z₁ * (wI * wJ)) := by group
    · rw [length_mul_of_forall_not_isRightDescent cs hq hk]
      omega

/-- **Tang, Lemma 5.3 (existence part).** Let `W_J` be finite and let `q` be minimal in `q W_J`.
There are `K ⊆ S` with `W_K` finite and `p, z ∈ W` such that `z Π_J = Π_K`, `p` is minimal in
`p W_K`, `p W_K` has no common simple right descent, and for every `k ∈ W_J`:
`q k = p (z k z⁻¹) z` with `z k z⁻¹ ∈ W_K`, `ℓ(z k z⁻¹) = ℓ(k)` and
`ℓ(q k) = ℓ(p) + ℓ(k) + ℓ(z)`. In particular `z` is a common additive right suffix of `q W_J`.
(The paper also shows that `z` is the greatest such suffix; that part is not formalized.) -/
theorem exists_suffix_factorization [Finite B] {J : Set B} (hJ : (parabolic cs J : Set W).Finite)
    {q : W} (hq : ∀ i ∈ J, ¬cs.IsRightDescent q i) :
    ∃ (K : Set B) (p z : W), (parabolic cs K : Set W).Finite ∧
      (∀ i ∈ J, ∃ j ∈ K, rho cs z (simpleRoot i) = simpleRoot j) ∧
      (∀ j ∈ K, ∃ i ∈ J, rho cs z (simpleRoot i) = simpleRoot j) ∧
      (∀ j ∈ K, ¬cs.IsRightDescent p j) ∧
      (¬∃ s : B, ∀ k ∈ parabolic cs K, cs.IsRightDescent (p * k) s) ∧
      ∀ k ∈ parabolic cs J, z * k * z⁻¹ ∈ parabolic cs K ∧ q * k = p * (z * k * z⁻¹) * z ∧
        cs.length (z * k * z⁻¹) = cs.length k ∧
        cs.length (q * k) = cs.length p + cs.length k + cs.length z ∧ IsSuffix cs z (q * k) := by
  obtain ⟨K, p, z, hK, hzJ, hzK, hpK, hterm, hfac⟩ :=
    exists_suffix_factorization_aux cs _ J q rfl hJ hq
  refine ⟨K, p, z, hK, hzJ, hzK, hpK, hterm, fun k hk => ?_⟩
  obtain ⟨hmK, hfk, hlk, hLk⟩ := hfac k hk
  refine ⟨hmK, hfk, hlk, hLk, ?_⟩
  have e : q * k * z⁻¹ = p * (z * k * z⁻¹) := by rw [hfk]; group
  have l1 := length_mul_of_forall_not_isRightDescent cs hpK hmK
  show cs.length (q * k * z⁻¹) + cs.length z = cs.length (q * k)
  rw [e, l1, hlk, hLk]

end LusztigBound
