/-
The boundary of a cone whose boundary roots are fold roots consists of simple roots, and
Proposition 5.5 of Q. Tang, *Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210.

Let `C = C(y)` and suppose that every boundary root `η ∈ ∂C` has the form `-w⁻¹ α_s` for some
`w` with `C(w) = C` (Lemma 4.4 gives this for the element `y` of the paper). Then every boundary
root is a simple root (`simple_of_mem_boundary`), and therefore `y = u w_J` with `J` the right
descent set of `y`, `u` the minimal representative of `y W_J`, and
`ℓ(u w_J u⁻¹) = 2 ℓ(u) + ℓ(w_J)` (`exists_parabolic_factorization`, Proposition 5.5).

The paper reaches this through Proposition 4.6 (the boundary is the simple system of a finite
reflection subgroup; Dyer's theory), Proposition 5.1 (finite subgroups lie in conjugates of
finite parabolic subgroups), Lemmas 5.2, 5.3 (subword property, joins in the weak order) and
Theorem 5.4. The proof here is a direct induction and uses none of these. A boundary root is
`γ = d α_j` with `d ∈ C` (the pair of the definition of the boundary). If `d ≠ e`, let `t` be a
right descent of `d`, let `J` be the set of the `i` with `d α_i ∈ ∂C`, and `I = J ∪ {t}`. For
every `w` with `C(w) = C` the element `w d` has all of `I` as right descents; so `W_I` is finite
and `w d = q w_I` with `q` minimal in `q W_I`. Put `u = w_I w_J`.

* For every `η ∈ ∂C`, `u d⁻¹ η` is positive. Otherwise `β = d⁻¹ η` is a positive root of `W_I`.
  Take `w` with `C(w) = C` and `w η = -α_{t'}`, and write `w d = q w_I`. Then `q` maps the
  positive root `-w_I β` of `W_I` to the simple root `α_{t'}`; so `-w_I β` is simple, and by
  opposition `β` is a simple root `α_{i₁}`. Then `i₁ ∈ J`, and `u α_{i₁}` is positive.
* Hence `c = d u⁻¹ ∈ C` by (3.4), and `ℓ(y c) = ℓ(y) + ℓ(c)`. Since `y c = (y d w_I)(w_I w_J w_I)`
  this gives `ℓ(c) = ℓ(d) - (ℓ(w_I) - ℓ(w_J)) < ℓ(d)`.
* `γ = c (u α_j)`, and `u α_j` is a simple root by opposition. Induction on `ℓ(d)`.
-/
import LusztigBound.Sharp.FoldRoots
import LusztigBound.Sharp.ParabolicLength

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### The boundary roots are simple -/

/-- The induction on `ℓ(d)`: if `d ∈ C(y)` and `d α_j` is a boundary root, then `d α_j` is a
simple root. -/
theorem simple_of_rho_mem_boundary_aux [Finite B] {y : W}
    (hfold : ∀ γ ∈ boundary cs (cone cs y), ∃ (w : W) (s : B),
      cone cs w = cone cs y ∧ rho cs w γ = -simpleRoot s) :
    ∀ (n : ℕ) (d : W), cs.length d = n → d ∈ cone cs y → ∀ j : B,
      rho cs d (simpleRoot j) ∈ boundary cs (cone cs y) →
      ∃ i, rho cs d (simpleRoot j) = simpleRoot i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hdn hdC j hj
  by_cases hd1 : d = 1
  · exact ⟨j, by rw [hd1, rho_one]⟩
  obtain ⟨t, ht⟩ := cs.exists_rightDescent_of_ne_one hd1
  -- `J`: the walls of the boundary at the chamber `d`; `I = J ∪ {t}`
  obtain ⟨J, hJdef⟩ : ∃ J : Set B, ∀ i, i ∈ J ↔
      rho cs d (simpleRoot i) ∈ boundary cs (cone cs y) :=
    ⟨{i | rho cs d (simpleRoot i) ∈ boundary cs (cone cs y)}, fun _ => Iff.rfl⟩
  obtain ⟨I, hIdef⟩ : ∃ I : Set B, ∀ i, i ∈ I ↔ i = t ∨ i ∈ J :=
    ⟨insert t J, fun _ => Set.mem_insert_iff⟩
  have hJI : J ⊆ I := fun i hi => (hIdef i).mpr (Or.inr hi)
  have htI : t ∈ I := (hIdef t).mpr (Or.inl rfl)
  have htJ : t ∉ J := by
    intro h
    have hpos : IsPosRoot cs (rho cs d (simpleRoot t)) :=
      (isInversion_of_mem_boundary cs ((hJdef t).mp h)).isPosRoot
    exact hpos.isRoot.not_nonpos_of_nonneg hpos.nonneg (nonpos_rho_simpleRoot cs ht)
  have hjJ : j ∈ J := (hJdef j).mpr hj
  -- every `i ∈ I` is a right descent of `g d`, for every `g` with `C(g) = C(y)`
  have hdesc : ∀ g : W, cone cs g = cone cs y → ∀ i ∈ I, cs.IsRightDescent (g * d) i := by
    intro g hg i hi
    have hdg : d ∈ cone cs g := hg ▸ hdC
    rcases (hIdef i).mp hi with hit | hiJ
    · rw [hit]
      have h1 := cs.length_mul_le g (d * cs.simple t)
      rw [← mul_assoc] at h1
      have h2 : cs.length (d * cs.simple t) < cs.length d := ht
      have h3 : cs.length (g * d) = cs.length g + cs.length d := hdg
      show cs.length (g * d * cs.simple t) < cs.length (g * d)
      omega
    · have hb : rho cs d (simpleRoot i) ∈ boundary cs (cone cs g) := by
        rw [hg]
        exact (hJdef i).mp hiJ
      have hinv := isInversion_of_mem_boundary cs hb
      rw [isRightDescent_iff_nonpos, rho_mul]
      exact hinv.nonpos
  -- `W_I` and `W_J` are finite, with longest elements `w_I` and `w_J`
  have hfinI : (parabolic cs I : Set W).Finite :=
    finite_parabolic_of_forall_isRightDescent cs (hdesc y rfl)
  have hfinJ : (parabolic cs J : Set W).Finite := hfinI.subset (parabolic_mono cs hJI)
  obtain ⟨wI, hwI⟩ := exists_isLongest_of_finite cs hfinI
  obtain ⟨wJ, hwJ⟩ := exists_isLongest_of_finite cs hfinJ
  have hwJI : wJ ∈ parabolic cs I := parabolic_mono cs hJI hwJ.1
  have huI : wI * wJ ∈ parabolic cs I := (parabolic cs I).mul_mem hwI.1 hwJI
  -- `u = w_I w_J` maps `α_i`, `i ∈ J`, to a simple root (opposition, twice)
  have hu : ∀ i ∈ J, ∃ i' ∈ I, rho cs (wI * wJ) (simpleRoot i) = simpleRoot i' := by
    intro i hi
    obtain ⟨i₁, hi₁, e₁⟩ := hwJ.exists_rho_simpleRoot hi
    obtain ⟨i', hi', e'⟩ := hwI.exists_rho_simpleRoot (hJI hi₁)
    exact ⟨i', hi', by rw [rho_mul, e₁, map_neg, e', neg_neg]⟩
  -- for every boundary root `η`, `u d⁻¹ η` is positive
  have hnob : ∀ η ∈ boundary cs (cone cs y), Nonneg (rho cs (wI * wJ) (rho cs d⁻¹ η)) := by
    intro η hη
    have hηpos : IsPosRoot cs η := (isInversion_of_mem_boundary cs hη).isPosRoot
    have hβnn : Nonneg (rho cs d⁻¹ η) :=
      nonneg_rho_of_not_isInversion cs hηpos ((mem_cone_iff_boundary cs).mp hdC η hη)
    have hβpos : IsPosRoot cs (rho cs d⁻¹ η) := ⟨hηpos.isRoot.map_rho d⁻¹, hβnn⟩
    by_contra hnot
    have hinv : IsInversion cs (wI * wJ) (rho cs d⁻¹ η) :=
      ⟨hβpos, (hβpos.isRoot.map_rho _).nonpos_of_not_nonneg hnot⟩
    have hβI : rho cs d⁻¹ η ∈ parabolicRoots cs I :=
      mem_parabolicRoots_of_isInversion cs huI hinv
    -- a fold at `η`
    obtain ⟨w, t', hw, hwη⟩ := hfold η hη
    have hq : ∀ i ∈ I, ¬cs.IsRightDescent (w * d * wI) i := fun i hi =>
      not_isRightDescent_mul_longest cs (hdesc w hw) hwI hi
    -- `δ = -w_I β` is a positive root of `W_I` with `q δ = α_{t'}`
    have hwIβ := (hwI.isInversion hβI hβpos).nonpos
    have hδpos : IsPosRoot cs (-(rho cs wI (rho cs d⁻¹ η))) :=
      ⟨(hβpos.isRoot.map_rho wI).neg, hwIβ.neg⟩
    have hδI : -(rho cs wI (rho cs d⁻¹ η)) ∈ parabolicRoots cs I :=
      neg_mem_parabolicRoots cs (rho_mem_parabolicRoots cs hwI.1 hβI)
    have hqδ : rho cs (w * d * wI) (-(rho cs wI (rho cs d⁻¹ η))) = simpleRoot t' := by
      rw [map_neg, rho_mul, ← rho_mul cs wI wI, hwI.mul_self, rho_one, rho_mul, rho_rho_inv,
        hwη, neg_neg]
    obtain ⟨i₀, hi₀, hδ⟩ := eq_simpleRoot_of_rho_eq_simpleRoot cs hq hδI hδpos hqδ
    -- so `β = -w_I α_{i₀} = α_{i₁}`
    obtain ⟨i₁, hi₁, e₁⟩ := hwI.exists_rho_simpleRoot hi₀
    have hβ : rho cs d⁻¹ η = simpleRoot i₁ := by
      have h1 : rho cs wI (rho cs d⁻¹ η) = -simpleRoot i₀ := neg_eq_iff_eq_neg.mp hδ
      have h2 := congrArg (rho cs wI) h1
      rw [← rho_mul, hwI.mul_self, rho_one, map_neg, e₁, neg_neg] at h2
      exact h2
    -- `i₁ ∈ J`, and `u α_{i₁}` is positive
    have hi₁J : i₁ ∈ J := by
      rw [hJdef, ← hβ, rho_rho_inv]
      exact hη
    obtain ⟨i', -, e'⟩ := hu i₁ hi₁J
    apply hnot
    rw [hβ, e']
    exact nonneg_simpleRoot i'
  -- `c = d u⁻¹` lies in the cone
  have hcC : d * (wI * wJ)⁻¹ ∈ cone cs y := by
    rw [mem_cone_iff_boundary]
    intro η hη hinv
    have hηpos : IsPosRoot cs η := (isInversion_of_mem_boundary cs hη).isPosRoot
    have h1 := hinv.nonpos
    rw [mul_inv_rev, inv_inv, rho_mul] at h1
    exact ((hηpos.isRoot.map_rho d⁻¹).map_rho (wI * wJ)).not_nonpos_of_nonneg (hnob η hη) h1
  -- lengths: `y c = (y d w_I)(w_I w_J w_I)`
  have hq : ∀ i ∈ I, ¬cs.IsRightDescent (y * d * wI) i := fun i hi =>
    not_isRightDescent_mul_longest cs (hdesc y rfl) hwI hi
  have hx : wI * wJ * wI ∈ parabolic cs I := (parabolic cs I).mul_mem huI hwI.1
  have e1 : y * (d * (wI * wJ)⁻¹) = y * d * wI * (wI * wJ * wI) := by
    have h1 : (wI * wJ)⁻¹ = wJ * wI := by rw [mul_inv_rev, hwI.inv_eq, hwJ.inv_eq]
    have h2 : y * d * wI * (wI * wJ * wI) = y * d * (wI * wI) * (wJ * wI) := by
      simp only [mul_assoc]
    rw [h1, h2, hwI.mul_self, mul_one, mul_assoc]
  have e2 : y * d * wI * wI = y * d := by rw [mul_assoc, hwI.mul_self, mul_one]
  have l1 := length_mul_of_forall_not_isRightDescent cs hq hx
  have l2 := length_mul_of_forall_not_isRightDescent cs hq hwI.1
  rw [e2] at l2
  rw [← e1] at l1
  have l3 : cs.length (y * (d * (wI * wJ)⁻¹)) = cs.length y + cs.length (d * (wI * wJ)⁻¹) := hcC
  have l4 : cs.length (y * d) = cs.length y + cs.length d := hdC
  have l5 := hwI.length_mul hwJI
  have l6 := hwI.length_mul' huI
  have l7 : cs.length wJ < cs.length wI := by
    refine lt_of_le_of_ne (hwI.2 wJ hwJI) fun heq => ?_
    have hlong : IsLongest cs I wJ := ⟨hwJI, fun k hk => (hwI.2 k hk).trans heq.ge⟩
    exact not_isRightDescent_of_mem_parabolic cs hwJ.1 htJ (hlong.isRightDescent htI)
  have hlt : cs.length (d * (wI * wJ)⁻¹) < n := by omega
  -- `d α_j = c α_{j'}`: apply the induction hypothesis to `c`
  obtain ⟨j', -, ej⟩ := hu j hjJ
  have hrho : rho cs (d * (wI * wJ)⁻¹) (simpleRoot j') = rho cs d (simpleRoot j) := by
    rw [rho_mul, ← ej, rho_inv_rho]
  have hres := ih _ hlt (d * (wI * wJ)⁻¹) rfl hcC j' (by rw [hrho]; exact hj)
  rwa [hrho] at hres

/-- Let `C = C(y)`, and suppose that every boundary root `η ∈ ∂C` has the form `-w⁻¹ α_s` with
`C(w) = C`. Then every boundary root of `C` is a simple root. -/
theorem simple_of_mem_boundary [Finite B] {y : W}
    (hfold : ∀ γ ∈ boundary cs (cone cs y), ∃ (w : W) (s : B),
      cone cs w = cone cs y ∧ rho cs w γ = -simpleRoot s)
    {γ : B →₀ ℝ} (hγ : γ ∈ boundary cs (cone cs y)) : ∃ i, γ = simpleRoot i := by
  -- the pair of the definition of the boundary: `γ = d α_s` with `d = c s ∈ C(y)`
  have hγ' := hγ
  obtain ⟨hpos, c, s, hc, hcs, hr⟩ := hγ'
  obtain ⟨-, hγeq, -⟩ := boundary_witness cs hpos hc hcs hr
  have hd : rho cs (c * cs.simple s) (simpleRoot s) = γ := by
    rw [rho_mul, rho_simple_simpleRoot, map_neg, hγeq]
  have hres := simple_of_rho_mem_boundary_aux cs hfold _ (c * cs.simple s) rfl hcs s
    (by rw [hd]; exact hγ)
  rwa [hd] at hres

/-! ### Proposition 5.5 -/

/-- **Proposition 5.5** (the Coxeter group part). If every boundary root of `C(y)` is simple,
then `y = u w_J`, where `J` is the right descent set of `y`, `W_J` is finite with longest
element `w_J`, `u` is the minimal representative of `y W_J`, and
`ℓ(u w_J u⁻¹) = 2 ℓ(u) + ℓ(w_J)`. -/
theorem exists_parabolic_factorization [Finite B] {y : W}
    (hsimple : ∀ γ ∈ boundary cs (cone cs y), ∃ i, γ = simpleRoot i) :
    ∃ (J : Set B) (u w : W), (parabolic cs J : Set W).Finite ∧ IsLongest cs J w ∧
      (∀ k ∈ parabolic cs J, cs.length (u * k) = cs.length u + cs.length k) ∧
      y = u * w ∧ cs.length (u * w * u⁻¹) = 2 * cs.length u + cs.length w := by
  have hd : ∀ i ∈ {s : B | cs.IsRightDescent y s}, cs.IsRightDescent y i := fun i hi => hi
  have hfin := finite_parabolic_of_forall_isRightDescent cs hd
  obtain ⟨w, hw⟩ := exists_isLongest_of_finite cs hfin
  have hq : ∀ i ∈ {s : B | cs.IsRightDescent y s}, ¬cs.IsRightDescent (y * w) i := fun i hi =>
    not_isRightDescent_mul_longest cs hd hw hi
  have hadd : ∀ k ∈ parabolic cs {s : B | cs.IsRightDescent y s},
      cs.length (y * w * k) = cs.length (y * w) + cs.length k := fun k hk =>
    length_mul_of_forall_not_isRightDescent cs hq hk
  have hy : y = y * w * w := by rw [mul_assoc, hw.mul_self, mul_one]
  -- `u⁻¹ ∈ C(y)`: no boundary root `α_i` (`i` a right descent of `y`) is inverted by `u`
  have hmem : (y * w)⁻¹ ∈ cone cs y := by
    rw [mem_cone_iff_boundary]
    intro γ hγ hinv
    obtain ⟨i, rfl⟩ := hsimple γ hγ
    have hi : cs.IsRightDescent y i :=
      isInversion_simpleRoot_iff.mp (isInversion_of_mem_boundary cs hγ)
    rw [inv_inv] at hinv
    exact hq i hi (isInversion_simpleRoot_iff.mp hinv)
  refine ⟨_, y * w, w, hfin, hw, hadd, hy, ?_⟩
  have h1 : cs.length (y * (y * w)⁻¹) = cs.length y + cs.length (y * w)⁻¹ := hmem
  have h2 := hadd w hw.1
  have h3 := cs.length_inv (y * w)
  rw [← hy] at h2 ⊢
  omega

end LusztigBound
