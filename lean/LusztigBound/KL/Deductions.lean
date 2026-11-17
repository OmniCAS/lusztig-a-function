/-
Lusztig's deductions 14.4–14.14 between the conjectures P1–P15
(G. Lusztig, *Hecke algebras with unequal parameters*, §14): if the auxiliary statement `P̃` and
P1, P2, P3 hold, then P4–P11, P13 and P14 hold (`KLData.P4_P14_of_P1_P2_P3_Ptilde`). The
statements are those of `Challenge/Deductions.lean`.

* 14.4 `P4_of_Ptilde`, 14.5 `P5_of_P1_P3`, 14.6 `P6_of_P2_P3`, 14.7 `P7_of_P2_P3_P4_P5`,
  14.8 `P8_of_P7`, 14.9 `P9_of_Ptilde_P4_P8`, 14.10 `P10_of_P9`, 14.13
  `P13_of_Ptilde_P2_P3_P4_P6_P7_P8`, 14.14 `P14_of_P6_P13`.
* 14.11 (`P11_of_P4_P9_P10`) is in `LusztigBound/KL/Cells.lean`; 14.12 (P12, with the parabolic
  subgroups) is in `LusztigBound/KL/ParabolicSub.lean`.

They rest on the facts of the book proved in `KL/Inverse.lean` (symmetry under inversion),
`KL/Ideals.lean` (Lemma 8.2), `KL/TraceKL.lean` (the trace identity 14.5(a)) and
`KL/Leading.lean` (every `p_{1,z}` has a leading term).

A remark on 14.13. The book lists the hypotheses `P̃`, P2, P3, P4, P6, P8. Its argument also uses
the cyclic symmetry P7, in the two places where it passes from `γ_{x⁻¹,x,d} ≠ 0` to
`γ_{x,d,x⁻¹} ≠ 0` and from `γ_{u,d,x'⁻¹} ≠ 0` to `γ_{x'⁻¹,u,d} ≠ 0` (it cites P8 there, which
gives no such statement). So P7 is a hypothesis of 14.13 here. In the combined statement this
makes no difference, since P7 is available.
-/
import LusztigBound.KL.TraceKL
import LusztigBound.KL.Leading

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-- The coefficient of `v^{2n}` in a sum of products `f_i g_i`, when `f_i` and `g_i` have degree
`≤ n` for every `i` with `g_i ≠ 0`. -/
theorem coeff_sum_mul_top {ι : Type*} {s : Finset ι} {f g : ι → ℤ[T;T⁻¹]} {n : ℤ}
    (h : ∀ i ∈ s, g i ≠ 0 → DegLE (f i) n ∧ DegLE (g i) n) :
    (∑ i ∈ s, f i * g i).coeff (n + n) = ∑ i ∈ s, (f i).coeff n * (g i).coeff n := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hg : g i = 0
  · rw [hg, mul_zero]
    simp
  · obtain ⟨h1, h2⟩ := h i hi hg
    exact coeff_mul_top h1 h2

namespace KLData

variable {hb : HeckeBasis cs L H} (D : KLData hb)

/-! ### Degrees -/

theorem degLE_h (x y z : W) : DegLE (D.h x y z) (D.a z : ℤ) := fun k hk => by
  by_contra hne
  have := D.a_bound x y z k hne
  omega

theorem h_ne_zero_of_gamma_ne_zero {x y z : W} (h : D.gamma x y z ≠ 0) : D.h x y z⁻¹ ≠ 0 := by
  intro h0
  apply h
  unfold KLData.gamma
  rw [h0]
  simp

/-- If `γ_{x,y,z} ≠ 0`, then `z⁻¹ ≤_L y` and `z ≤_L x⁻¹`. -/
theorem leL_of_gamma_ne_zero {x y z : W} (h : D.gamma x y z ≠ 0) :
    D.leL z⁻¹ y ∧ D.leL z x⁻¹ := by
  obtain ⟨hR, hL⟩ := D.le_of_h_ne_zero (D.h_ne_zero_of_gamma_ne_zero h)
  refine ⟨hL, ?_⟩
  have h' := (D.leR_inv z⁻¹ x).mp hR
  rwa [inv_inv] at h'

theorem a_le_of_isBound {N : ℕ} (hN : hb.IsBound N) (z : W) : D.a z ≤ N := by
  rw [D.a_eq]
  exact hb.aFun_le hN z

/-! ### 14.4 -/

/-- **Lusztig 14.4**: `P̃` implies P4. For one step `b ←_L c`: take `x, y` with
`γ_{x,y,c⁻¹} ≠ 0`; by `P̃`, `v^{a(c)}` occurs in some `h_{x',y,b}`, so `a(c) ≤ a(b)`. A step
`b ←_R c` is a step `b⁻¹ ←_L c⁻¹`. -/
theorem P4_of_Ptilde (hP : D.Ptilde) : D.P4 := by
  have stepL : ∀ b c : W, D.arrowL b c → D.a c ≤ D.a b := by
    intro b c hbc
    obtain ⟨x, y, hxy⟩ := D.a_attained c
    have hγ : D.gamma x y c⁻¹ ≠ 0 := by
      unfold KLData.gamma
      rw [inv_inv]
      exact hxy
    obtain ⟨x', hx'⟩ := hP x y c b hγ hbc
    exact_mod_cast D.a_bound x' y b _ hx'
  intro z z' hle
  unfold KLData.leLR at hle
  induction hle with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    refine le_trans ?_ ih
    rcases hbc with hL | hR
    · exact stepL _ _ hL
    · have h := stepL _ _ (D.arrowL_inv.mpr hR)
      rwa [D.a_inv, D.a_inv] at h

/-! ### 14.5 -/

/-- With P1: `p_{1,z} ∈ v^{-a(z)} ℤ[v⁻¹]`. -/
theorem degLE_p_one_of_P1 (h1 : D.P1) (z : W) : DegLE (D.p 1 z) (-(D.a z : ℤ)) := by
  obtain ⟨d, n, hd⟩ := D.hasLeadingTerms z
  have hle := h1 z d n hd
  intro k hk
  exact hd.2.2 k (by omega)

/-- With P1: `z ∈ 𝒟` if and only if `v^{-a(z)}` occurs in `p_{1,z}`. -/
theorem mem_distinguished_iff_of_P1 (h1 : D.P1) (z : W) :
    z ∈ D.distinguished ↔ (D.p 1 z).coeff (-(D.a z : ℤ)) ≠ 0 := by
  constructor
  · rintro ⟨n, hn⟩
    rw [hn.2.1]
    exact hn.1
  · intro h
    exact ⟨_, h, rfl, fun m hm => D.degLE_p_one_of_P1 h1 z m hm⟩

/-- With P1: the coefficient of `v⁰` in `h_{x,y,z} p_{1,z}` is `γ_{x,y,z⁻¹}` times the
coefficient of `v^{-a(z)}` in `p_{1,z}`. -/
theorem coeff_zero_h_mul_p (h1 : D.P1) (x y z : W) :
    (D.h x y z * D.p 1 z).coeff 0 =
      D.gamma x y z⁻¹ * (D.p 1 z).coeff (-(D.a z : ℤ)) := by
  have h := coeff_mul_top (D.degLE_h x y z) (D.degLE_p_one_of_P1 h1 z)
  rw [add_neg_cancel] at h
  rw [h]
  unfold KLData.gamma
  rw [inv_inv]

/-- **Lusztig 14.5**: with P1, `∑_z γ_{y⁻¹,y,z⁻¹} n'_z = 1`, where `n'_z` is the coefficient of
`v^{-a(z)}` in `p_{1,z}` (so `n'_z = n_z` for `z ∈ 𝒟` and `n'_z = 0` otherwise). -/
theorem sum_gamma_mul_coeff_eq_one (h1 : D.P1) (y : W) :
    ∑ z ∈ (D.h y⁻¹ y).support, D.gamma y⁻¹ y z⁻¹ * (D.p 1 z).coeff (-(D.a z : ℤ)) = 1 := by
  have h := (D.trace y⁻¹ y).1 (inv_mul_cancel y) 0 le_rfl
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_one_zero', sub_eq_zero,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun z _ => (D.coeff_zero_h_mul_p h1 y⁻¹ y z).symm

/-- **Lusztig 14.5**: P1 and P3 imply P5. -/
theorem P5_of_P1_P3 (h1 : D.P1) (h3 : D.P3) : D.P5 := by
  intro d y n hd hγ
  have hdD : d ∈ D.distinguished := ⟨n, hd⟩
  obtain ⟨d₀, -, huniq⟩ := h3 y
  have hsum := D.sum_gamma_mul_coeff_eq_one h1 y
  rw [Finset.sum_eq_single d⁻¹] at hsum
  · have hn : (D.p 1 d⁻¹).coeff (-(D.a d⁻¹ : ℤ)) = n := by
      rw [D.p_one_inv, D.a_inv]
      exact hd.2.1
    rw [inv_inv, hn] at hsum
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hsum with ⟨hg, hn'⟩ | ⟨hg, hn'⟩
    · exact ⟨by rw [hg, hn'], Or.inl hn'⟩
    · exact ⟨by rw [hg, hn'], Or.inr hn'⟩
  · intro z _ hz
    by_contra hne
    have hγz : D.gamma y⁻¹ y z⁻¹ ≠ 0 := left_ne_zero_of_mul hne
    have hcz : (D.p 1 z).coeff (-(D.a z : ℤ)) ≠ 0 := right_ne_zero_of_mul hne
    have hzD : z⁻¹ ∈ D.distinguished :=
      D.inv_mem_distinguished ((D.mem_distinguished_iff_of_P1 h1 z).mpr hcz)
    have e1 := huniq z⁻¹ ⟨hzD, hγz⟩
    have e2 := huniq d ⟨hdD, hγ⟩
    exact hz (inv_eq_iff_eq_inv.mp (e1.trans e2.symm))
  · intro hnot
    have h0 : D.gamma y⁻¹ y d⁻¹⁻¹ = 0 := by
      unfold KLData.gamma
      rw [inv_inv, Finsupp.notMem_support_iff.mp hnot]
      simp
    rw [h0, zero_mul]

/-! ### 14.6 -/

/-- **Lusztig 14.6**: P2 and P3 imply P6. -/
theorem P6_of_P2_P3 (h2 : D.P2) (h3 : D.P3) : D.P6 := by
  intro d hd
  obtain ⟨x, y, hxy⟩ := D.a_attained d⁻¹
  have hγ : D.gamma x y d ≠ 0 := hxy
  have hx := h2 d hd x y hγ
  rw [hx] at hγ
  have hγ' : D.gamma y⁻¹ y d⁻¹ ≠ 0 := by
    have e := D.gamma_inv y⁻¹ y d
    rw [inv_inv] at e
    rw [← e]
    exact hγ
  obtain ⟨d₀, -, huniq⟩ := h3 y
  have e1 := huniq d ⟨hd, hγ⟩
  have e2 := huniq d⁻¹ ⟨D.inv_mem_distinguished hd, hγ'⟩
  exact mul_eq_one_iff_eq_inv.mpr (e1.trans e2.symm)

/-! ### 14.7 -/

/-- The coefficient of `c_d` in `(c_x c_y) c_z = c_x (c_y c_z)`. -/
theorem assoc_coeff (x y z d : W) :
    ∑ z' ∈ (D.h x y).support, D.h x y z' * D.h z' z d =
      ∑ x' ∈ (D.h y z).support, D.h y z x' * D.h x x' d := by
  have e1 : hb.klBasis.repr (D.c x * D.c y * D.c z) d =
      ∑ z' ∈ (D.h x y).support, D.h x y z' * D.h z' z d := by
    rw [D.mul_eq x y, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, map_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul, D.h_apply z' z d, D.c_eq]
    rfl
  have e2 : hb.klBasis.repr (D.c x * (D.c y * D.c z)) d =
      ∑ x' ∈ (D.h y z).support, D.h y z x' * D.h x x' d := by
    rw [D.mul_eq y z, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, map_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, D.h_apply x x' d, D.c_eq]
    rfl
  rw [← e1, ← e2, mul_assoc]

/-- **Lusztig 14.7(a).** Let `d ∈ 𝒟` with `γ_{x,y,z} ≠ 0`, `γ_{z⁻¹,z,d} ≠ 0` and
`a(d) = a(z)`. Then `γ_{x,y,z} = γ_{y,z,x}`. (Compare the coefficients of `v^{2a(d)}` in the two
expressions for the coefficient of `c_d` in `c_x c_y c_z`.) -/
theorem gamma_cyclic_of (h2 : D.P2) (h3 : D.P3) (h4 : D.P4) (h5 : D.P5) {x y z d : W}
    (hd : d ∈ D.distinguished) (hγ : D.gamma x y z ≠ 0) (hγd : D.gamma z⁻¹ z d ≠ 0)
    (ha : D.a d = D.a z) : D.gamma x y z = D.gamma y z x := by
  have h6 := D.P6_of_P2_P3 h2 h3
  have hdd : d⁻¹ = d := inv_eq_of_mul_eq_one_left (h6 d hd)
  obtain ⟨nd, hnd⟩ := id hd
  -- `a(x) ≤ a(d)`
  have hax : D.a x ≤ D.a d := by
    have h1 := (D.le_of_h_ne_zero (D.h_ne_zero_of_gamma_ne_zero hγ)).1
    have h2' := h4 x z⁻¹ (D.leLR_of_leR h1)
    rw [D.a_inv] at h2'
    omega
  have hcoeff : ∀ u v : W, (D.h u v d).coeff (D.a d : ℤ) = D.gamma u v d := by
    intro u v
    unfold KLData.gamma
    rw [hdd]
  have hg1 : (D.h x y z⁻¹).coeff (D.a d : ℤ) = D.gamma x y z := by
    unfold KLData.gamma
    rw [D.a_inv, ha]
  -- the left side
  have hL : (∑ z' ∈ (D.h x y).support, D.h x y z' * D.h z' z d).coeff
      ((D.a d : ℤ) + (D.a d : ℤ)) = D.gamma x y z * D.gamma z⁻¹ z d := by
    have hstep := coeff_sum_mul_top (s := (D.h x y).support) (f := fun z' => D.h x y z')
      (g := fun z' => D.h z' z d) (n := (D.a d : ℤ)) (fun z' _ hne => by
        have hne' : D.h z' z d ≠ 0 := hne
        have h1 := (D.le_of_h_ne_zero hne').1
        have h2' := h4 z' d (D.leLR_of_leR h1)
        exact ⟨(D.degLE_h x y z').mono (by exact_mod_cast h2'), D.degLE_h z' z d⟩)
    rw [hstep, Finset.sum_eq_single z⁻¹]
    · show (D.h x y z⁻¹).coeff (D.a d : ℤ) * (D.h z⁻¹ z d).coeff (D.a d : ℤ) = _
      rw [hcoeff z⁻¹ z, hg1]
    · intro z' _ hz'
      show (D.h x y z').coeff (D.a d : ℤ) * (D.h z' z d).coeff (D.a d : ℤ) = 0
      rw [hcoeff z' z]
      by_contra hne
      exact hz' (h2 d hd z' z (right_ne_zero_of_mul hne))
    · intro hnot
      show (D.h x y z⁻¹).coeff (D.a d : ℤ) * (D.h z⁻¹ z d).coeff (D.a d : ℤ) = 0
      rw [Finsupp.notMem_support_iff.mp hnot]
      simp
  -- the right side
  have hR : (∑ x' ∈ (D.h y z).support, D.h y z x' * D.h x x' d).coeff
      ((D.a d : ℤ) + (D.a d : ℤ)) = (D.h y z x⁻¹).coeff (D.a d : ℤ) * D.gamma x x⁻¹ d := by
    have hstep := coeff_sum_mul_top (s := (D.h y z).support) (f := fun x' => D.h y z x')
      (g := fun x' => D.h x x' d) (n := (D.a d : ℤ)) (fun x' _ hne => by
        have hne' : D.h x x' d ≠ 0 := hne
        have h1 := (D.le_of_h_ne_zero hne').2
        have h2' := h4 x' d (D.leLR_of_leL h1)
        exact ⟨(D.degLE_h y z x').mono (by exact_mod_cast h2'), D.degLE_h x x' d⟩)
    rw [hstep, Finset.sum_eq_single x⁻¹]
    · show (D.h y z x⁻¹).coeff (D.a d : ℤ) * (D.h x x⁻¹ d).coeff (D.a d : ℤ) = _
      rw [hcoeff x x⁻¹]
    · intro x' _ hx'
      show (D.h y z x').coeff (D.a d : ℤ) * (D.h x x' d).coeff (D.a d : ℤ) = 0
      rw [hcoeff x x']
      by_contra hne
      have hxx' := h2 d hd x x' (right_ne_zero_of_mul hne)
      exact hx' (by rw [hxx', inv_inv])
    · intro hnot
      show (D.h y z x⁻¹).coeff (D.a d : ℤ) * (D.h x x⁻¹ d).coeff (D.a d : ℤ) = 0
      rw [Finsupp.notMem_support_iff.mp hnot]
      simp
  have hassoc : D.gamma x y z * D.gamma z⁻¹ z d =
      (D.h y z x⁻¹).coeff (D.a d : ℤ) * D.gamma x x⁻¹ d := by
    rw [← hL, ← hR, D.assoc_coeff x y z d]
  have hne : (D.h y z x⁻¹).coeff (D.a d : ℤ) * D.gamma x x⁻¹ d ≠ 0 := by
    rw [← hassoc]
    exact mul_ne_zero hγ hγd
  have hc : (D.h y z x⁻¹).coeff (D.a d : ℤ) ≠ 0 := left_ne_zero_of_mul hne
  have hγx : D.gamma x x⁻¹ d ≠ 0 := right_ne_zero_of_mul hne
  have hax' : D.a d ≤ D.a x := by
    have h1 := D.a_bound y z x⁻¹ _ hc
    rw [D.a_inv] at h1
    exact_mod_cast h1
  have hg2 : (D.h y z x⁻¹).coeff (D.a d : ℤ) = D.gamma y z x := by
    unfold KLData.gamma
    rw [D.a_inv, le_antisymm hax hax']
  rw [hg2] at hassoc
  -- P5: both `γ_{z⁻¹,z,d}` and `γ_{x,x⁻¹,d}` are `n_d`
  have e1 := (h5 d z nd hnd hγd).1
  have hγx' : D.gamma x⁻¹⁻¹ x⁻¹ d ≠ 0 := by
    rw [inv_inv]
    exact hγx
  have e2 := (h5 d x⁻¹ nd hnd hγx').1
  rw [inv_inv] at e2
  rw [e1, e2] at hassoc
  exact mul_right_cancel₀ hnd.1 hassoc

/-- **Lusztig 14.7(b).** Let `d ∈ 𝒟` with `γ_{z⁻¹,z,d} ≠ 0`. Then `a(z) = a(d)`. (Descending
induction on `a(z)`, which is bounded above.) -/
theorem a_eq_of_gamma_ne_zero (h2 : D.P2) (h3 : D.P3) (h4 : D.P4) (h5 : D.P5) {z d : W}
    (hd : d ∈ D.distinguished) (hγ : D.gamma z⁻¹ z d ≠ 0) : D.a z = D.a d := by
  obtain ⟨N, hN⟩ := D.bounded
  have key : ∀ (k : ℕ) (z d : W), d ∈ D.distinguished → D.gamma z⁻¹ z d ≠ 0 →
      N - D.a z = k → D.a z = D.a d := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro z d hd hγ hk
    have h1 : D.a z ≤ D.a d := by
      have hle := (D.le_of_h_ne_zero (D.h_ne_zero_of_gamma_ne_zero hγ)).2
      have h := h4 z d⁻¹ (D.leLR_of_leL hle)
      rwa [D.a_inv] at h
    by_contra hne
    have hlt : D.a z < D.a d := lt_of_le_of_ne h1 hne
    obtain ⟨d', ⟨hd', hγ'⟩, -⟩ := h3 d
    have hNd := D.a_le_of_isBound hN d
    have hdd' : D.a d = D.a d' := ih (N - D.a d) (by omega) d d' hd' hγ' rfl
    have hcyc := D.gamma_cyclic_of h2 h3 h4 h5 hd' hγ hγ' hdd'.symm
    rw [hcyc] at hγ
    have hle2 := (D.le_of_h_ne_zero (D.h_ne_zero_of_gamma_ne_zero hγ)).2
    rw [inv_inv] at hle2
    have h := h4 d z (D.leLR_of_leL hle2)
    omega
  exact key _ z d hd hγ rfl

/-- **Lusztig 14.7**: P2, P3, P4 and P5 imply P7. -/
theorem P7_of_P2_P3_P4_P5 (h2 : D.P2) (h3 : D.P3) (h4 : D.P4) (h5 : D.P5) : D.P7 := by
  have key : ∀ x y z : W, D.gamma x y z ≠ 0 → D.gamma x y z = D.gamma y z x := by
    intro x y z hγ
    obtain ⟨d, ⟨hd, hγd⟩, -⟩ := h3 z
    have ha := D.a_eq_of_gamma_ne_zero h2 h3 h4 h5 hd hγd
    exact D.gamma_cyclic_of h2 h3 h4 h5 hd hγ hγd ha.symm
  intro x y z
  by_cases hγ : D.gamma x y z = 0
  · rw [hγ]
    by_contra hne
    have hne' : D.gamma y z x ≠ 0 := fun h => hne h.symm
    have e1 := key y z x hne'
    have e2 := key z x y (by rw [← e1]; exact hne')
    rw [e1, e2] at hne'
    exact hne' hγ
  · exact key x y z hγ

/-! ### 14.8 -/

/-- **Lusztig 14.8**: P7 implies P8. -/
theorem P8_of_P7 (h7 : D.P7) : D.P8 := by
  intro x y z hγ
  have h1 : D.gamma y z x ≠ 0 := by
    rw [← h7]
    exact hγ
  have h2 : D.gamma z x y ≠ 0 := by
    rw [← h7]
    exact h1
  obtain ⟨a1, a2⟩ := D.leL_of_gamma_ne_zero hγ
  obtain ⟨b1, b2⟩ := D.leL_of_gamma_ne_zero h1
  obtain ⟨c1, c2⟩ := D.leL_of_gamma_ne_zero h2
  exact ⟨⟨b2, c1⟩, ⟨c2, a1⟩, ⟨a2, b1⟩⟩

/-! ### 14.9 -/

/-- **Lusztig 14.9**: `P̃`, P4 and P8 imply P9. Along a chain `z' = z_0 ←_L z_1 ←_L ⋯ ←_L z_n = z`
the function `a` decreases weakly (P4); if `a(z') = a(z)` it is constant. For one step
`b ←_L c` with `a(b) = a(c)`: take `x, y` with `γ_{x,y,c⁻¹} ≠ 0`; by `P̃` there is `x'` with
`γ_{x',y,b⁻¹} ≠ 0`; by P8, `y ∼_L c` and `y ∼_L b`. -/
theorem P9_of_Ptilde_P4_P8 (hP : D.Ptilde) (h4 : D.P4) (h8 : D.P8) : D.P9 := by
  intro z z' hle
  unfold KLData.leL at hle
  induction hle with
  | refl => exact fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail b c hab hbc ih =>
    intro ha
    have h1 : D.a b ≤ D.a z' := h4 b z' (D.leLR_of_leL hab)
    have h2 : D.a c ≤ D.a b := h4 c b (Relation.ReflTransGen.single (Or.inl hbc))
    have hzb : D.a z' = D.a b := by omega
    have hbc' : D.a b = D.a c := by omega
    have e1 : D.eqvL z' b := ih hzb
    have e2 : D.eqvL b c := by
      obtain ⟨x, y, hxy⟩ := D.a_attained c
      have hγ : D.gamma x y c⁻¹ ≠ 0 := by
        unfold KLData.gamma
        rw [inv_inv]
        exact hxy
      obtain ⟨x', hx'⟩ := hP x y c b hγ hbc
      have hγ' : D.gamma x' y b⁻¹ ≠ 0 := by
        unfold KLData.gamma
        rw [inv_inv, hbc']
        exact hx'
      have k1 := (h8 x y c⁻¹ hγ).2.1
      have k2 := (h8 x' y b⁻¹ hγ').2.1
      rw [inv_inv] at k1 k2
      exact ⟨Relation.ReflTransGen.trans k2.2 k1.1, Relation.ReflTransGen.trans k1.2 k2.1⟩
    exact ⟨Relation.ReflTransGen.trans e1.1 e2.1, Relation.ReflTransGen.trans e2.2 e1.2⟩

/-! ### 14.10 -/

/-- **Lusztig 14.10**: P9 implies P10. Apply P9 to `z⁻¹`, `z'⁻¹`. -/
theorem P10_of_P9 (h9 : D.P9) : D.P10 := by
  intro z z' hle ha
  have h := h9 z⁻¹ z'⁻¹ ((D.leR_inv z' z).mp hle) (by rw [D.a_inv, D.a_inv, ha])
  have h' := D.eqvR_inv_of_eqvL h
  rwa [inv_inv, inv_inv] at h'

/-! ### 14.13 -/

/-- One step of 14.13. Let `d ∈ 𝒟` with `γ_{x⁻¹,x,d} ≠ 0`, and let `x' ←_L x` with
`a(x') = a(x)`. Then `γ_{x'⁻¹,x',d} ≠ 0`. -/
theorem gamma_ne_zero_of_arrowL (hP : D.Ptilde) (h2 : D.P2) (h7 : D.P7) {x x' d : W}
    (hd : d ∈ D.distinguished) (hγ : D.gamma x⁻¹ x d ≠ 0) (harr : D.arrowL x' x)
    (ha : D.a x' = D.a x) : D.gamma x'⁻¹ x' d ≠ 0 := by
  have h1 : D.gamma x d x⁻¹ ≠ 0 := by
    rw [← h7]
    exact hγ
  obtain ⟨u, hu⟩ := hP x d x x' h1 harr
  have h2' : D.gamma u d x'⁻¹ ≠ 0 := by
    unfold KLData.gamma
    rw [inv_inv, ha]
    exact hu
  have h3 : D.gamma x'⁻¹ u d ≠ 0 := by
    rw [h7]
    exact h2'
  have hu' : u = x' := (inv_injective (h2 d hd x'⁻¹ u h3)).symm
  rw [hu'] at h3
  exact h3

/-- The same along a chain inside a left cell: if `x' ∼_L x`, `d ∈ 𝒟` and `γ_{x⁻¹,x,d} ≠ 0`,
then `γ_{x'⁻¹,x',d} ≠ 0`. -/
theorem gamma_ne_zero_of_leL (hP : D.Ptilde) (h2 : D.P2) (h4 : D.P4) (h7 : D.P7) {x x' d : W}
    (hd : d ∈ D.distinguished) (hle : D.leL x' x) :
    D.leL x x' → D.gamma x⁻¹ x d ≠ 0 → D.gamma x'⁻¹ x' d ≠ 0 := by
  unfold KLData.leL at hle
  induction hle with
  | refl => exact fun _ h => h
  | @tail b c hab hbc ih =>
    intro hcx' hγc
    have hbx' : D.leL b x' := Relation.ReflTransGen.head hbc hcx'
    have ha1 : D.a c ≤ D.a b := h4 c b (Relation.ReflTransGen.single (Or.inl hbc))
    have ha2 : D.a b ≤ D.a c := h4 b c (D.leLR_of_leL (Relation.ReflTransGen.trans hcx' hab))
    exact ih hbx' (D.gamma_ne_zero_of_arrowL hP h2 h7 hd hγc hbc (le_antisymm ha2 ha1))

/-- **Lusztig 14.13**: `P̃`, P2, P3, P4, P6, P7 and P8 imply P13. (The book lists `P̃`, P2, P3,
P4, P6, P8; its argument uses the cyclic symmetry P7 in two places, see the head of this
file.) -/
theorem P13_of_Ptilde_P2_P3_P4_P6_P7_P8 (hP : D.Ptilde) (h2 : D.P2) (h3 : D.P3) (h4 : D.P4)
    (h6 : D.P6) (h7 : D.P7) (h8 : D.P8) : D.P13 := by
  -- every `d ∈ 𝒟` has some `y ∼_L d` with `γ_{y⁻¹,y,d} ≠ 0`
  have key : ∀ d ∈ D.distinguished, ∃ y : W, D.eqvL y d ∧ D.gamma y⁻¹ y d ≠ 0 := by
    intro d hd
    obtain ⟨x, y, hxy⟩ := D.a_attained d⁻¹
    have hγ : D.gamma x y d ≠ 0 := hxy
    have hx := h2 d hd x y hγ
    rw [hx] at hγ
    have hdd : d⁻¹ = d := inv_eq_of_mul_eq_one_left (h6 d hd)
    have h := (h8 y⁻¹ y d hγ).2.1
    rw [hdd] at h
    exact ⟨y, h, hγ⟩
  have transport : ∀ x x' d : W, d ∈ D.distinguished → D.eqvL x' x →
      D.gamma x⁻¹ x d ≠ 0 → D.gamma x'⁻¹ x' d ≠ 0 :=
    fun x x' d hd he hγ => D.gamma_ne_zero_of_leL hP h2 h4 h7 hd he.1 he.2 hγ
  refine ⟨fun x => ?_, fun x d hd hdx => ?_⟩
  · obtain ⟨d, ⟨hd, hγ⟩, huniq⟩ := h3 x
    have hdx : D.eqvL d x := by
      have h := (h8 x⁻¹ x d hγ).2.2
      rwa [inv_inv] at h
    refine ⟨d, ⟨hd, hdx⟩, ?_⟩
    rintro d' ⟨hd', hd'x⟩
    obtain ⟨y', hy', hγ'⟩ := key d' hd'
    have hxy' : D.eqvL x y' :=
      ⟨Relation.ReflTransGen.trans hd'x.2 hy'.2, Relation.ReflTransGen.trans hy'.1 hd'x.1⟩
    exact huniq d' ⟨hd', transport y' x d' hd' hxy' hγ'⟩
  · obtain ⟨y', hy', hγ'⟩ := key d hd
    have hxy' : D.eqvL x y' :=
      ⟨Relation.ReflTransGen.trans hdx.2 hy'.2, Relation.ReflTransGen.trans hy'.1 hdx.1⟩
    exact transport y' x d hd hxy' hγ'

/-! ### 14.14 -/

/-- **Lusztig 14.14**: P6 and P13 imply P14. -/
theorem P14_of_P6_P13 (h6 : D.P6) (h13 : D.P13) : D.P14 := by
  intro z
  obtain ⟨d, ⟨hd, hdz⟩, -⟩ := h13.1 z
  have hdd : d⁻¹ = d := inv_eq_of_mul_eq_one_left (h6 d hd)
  have hR : D.eqvR d⁻¹ z⁻¹ := D.eqvR_inv_of_eqvL hdz
  rw [hdd] at hR
  exact ⟨Relation.ReflTransGen.trans (D.leLR_of_leL hdz.2) (D.leLR_of_leR hR.1),
    Relation.ReflTransGen.trans (D.leLR_of_leR hR.2) (D.leLR_of_leL hdz.1)⟩

/-! ### 14.3–14.14 together -/

/-- **Lusztig 14.3–14.14, together**: `P̃`, P1, P2 and P3 imply P4–P11, P13 and P14. -/
theorem P4_P14_of_P1_P2_P3_Ptilde (hP : D.Ptilde) (h1 : D.P1) (h2 : D.P2) (h3 : D.P3) :
    D.P4 ∧ D.P5 ∧ D.P6 ∧ D.P7 ∧ D.P8 ∧ D.P9 ∧ D.P10 ∧ D.P11 ∧ D.P13 ∧ D.P14 := by
  have h4 := D.P4_of_Ptilde hP
  have h5 := D.P5_of_P1_P3 h1 h3
  have h6 := D.P6_of_P2_P3 h2 h3
  have h7 := D.P7_of_P2_P3_P4_P5 h2 h3 h4 h5
  have h8 := D.P8_of_P7 h7
  have h9 := D.P9_of_Ptilde_P4_P8 hP h4 h8
  have h10 := D.P10_of_P9 h9
  have h11 := D.P11_of_P4_P9_P10 h4 h9 h10
  have h13 := D.P13_of_Ptilde_P2_P3_P4_P6_P7_P8 hP h2 h3 h4 h6 h7 h8
  have h14 := D.P14_of_P6_P13 h6 h13
  exact ⟨h4, h5, h6, h7, h8, h9, h10, h11, h13, h14⟩

end KLData

end LusztigBound
