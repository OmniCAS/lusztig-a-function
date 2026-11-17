/-
The Kazhdan–Lusztig datum of `LusztigBound/Defs/Cells.lean` exists and is unique, and first
consequences of the definitions of that file. The conjectures P1–P15 themselves are not proved
here.

* `HeckeBasis.klData`: for a bounded `(W, S, L)`, the datum formed by the bar involution `bar`,
  the Kazhdan–Lusztig basis `kl`, the coordinates in the basis `klBasis` and the function
  `aFun`.
* `KLData.eq`: two data of the same Hecke algebra are equal. `nonempty_klData_iff`: a datum
  exists exactly when `(W, S, L)` is bounded. `nonempty_klData`: it exists in finite rank.
* `KLData.a_le_nL`: `a(z) ≤ N_L(W)` in finite rank.
* `KLData.IsLeading.unique`: `Δ(z)` and `n_z` are determined by `z`. `KLData.isLeading_one`:
  `Δ(1) = 0`, `n_1 = 1`.
* `KLData.P11_of_P4_P9_P10`: P4, P9 and P10 imply P11 (Lusztig 14.11).
-/
import LusztigBound.Defs.Cells
import LusztigBound.KL.AFunction

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-- The Kazhdan–Lusztig datum of a bounded `(W, S, L)`. -/
noncomputable def klData {N : ℕ} (hN : hb.IsBound N) : KLData hb where
  bar := hb.bar
  isBar := hb.isBar_bar
  c := hb.kl
  isKL := hb.isKL_kl
  h x y := hb.klBasis.repr (hb.kl x * hb.kl y)
  mul_eq _ _ := (hb.linearCombination_kl_repr _).symm
  bounded := ⟨N, hN⟩
  a := hb.aFun
  a_bound _ _ _ _ h := hb.le_aFun hN h
  a_attained z := hb.exists_coeff_aFun_ne_zero hN z

end HeckeBasis

namespace KLData

variable {hb : HeckeBasis cs L H} (D : KLData hb)

/-! ### Uniqueness and existence -/

theorem bar_eq : D.bar = hb.bar :=
  hb.eq_bar_of_isBar D.isBar

theorem c_eq : D.c = hb.kl :=
  hb.eq_kl_of_isKL D.isBar D.isKL

theorem h_apply (x y z : W) : D.h x y z = hb.klStructConst x y z := by
  have h := D.mul_eq x y
  rw [D.c_eq] at h
  exact hb.eq_klStructConst h z

theorem a_eq : D.a = hb.aFun := by
  obtain ⟨N, hN⟩ := D.bounded
  funext z
  apply le_antisymm
  · obtain ⟨x, y, h⟩ := D.a_attained z
    rw [D.h_apply] at h
    exact_mod_cast hb.le_aFun hN h
  · obtain ⟨x, y, h⟩ := hb.exists_coeff_aFun_ne_zero hN z
    rw [← D.h_apply] at h
    exact_mod_cast D.a_bound x y z _ h

/-- **The Kazhdan–Lusztig datum is unique**: the bar involution, the Kazhdan–Lusztig basis, the
structure constants `h_{x,y,z}` and the **a**-function are determined by the Hecke algebra with
its standard basis. -/
protected theorem eq (D D' : KLData hb) : D = D' := by
  have h1 : D.bar = D'.bar := D.bar_eq.trans D'.bar_eq.symm
  have h2 : D.c = D'.c := D.c_eq.trans D'.c_eq.symm
  have h3 : D.h = D'.h := by
    funext x y
    exact Finsupp.ext fun z => (D.h_apply x y z).trans (D'.h_apply x y z).symm
  have h4 : D.a = D'.a := D.a_eq.trans D'.a_eq.symm
  obtain ⟨bar, isBar, c, isKL, h, mul_eq, bounded, a, a_bound, a_attained⟩ := D
  obtain ⟨bar', isBar', c', isKL', h', mul_eq', bounded', a', a_bound', a_attained'⟩ := D'
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

instance : Subsingleton (KLData hb) :=
  ⟨KLData.eq⟩

/-- In finite rank the **a**-function is bounded by `N_L(W)`. -/
theorem a_le_nL [Finite B] (z : W) : D.a z ≤ nL cs L := by
  rw [D.a_eq]
  exact hb.aFun_le_nL z

/-! ### The leading term of `p_{1,z}` -/

/-- `Δ(z)` and `n_z` are determined by `z`. -/
theorem IsLeading.unique {D : KLData hb} {z : W} {d d' : ℕ} {n n' : ℤ}
    (h : D.IsLeading z d n) (h' : D.IsLeading z d' n') : d = d' ∧ n = n' := by
  have hd : d = d' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := h'.2.2 (-(d : ℤ)) (by omega)
      rw [h.2.1] at h0
      exact h.1 h0
    · have h0 := h.2.2 (-(d' : ℤ)) (by omega)
      rw [h'.2.1] at h0
      exact h'.1 h0
  subst hd
  exact ⟨rfl, h.2.1.symm.trans h'.2.1⟩

theorem p_one_one : D.p 1 1 = 1 := by
  unfold KLData.p HeckeBasis.stdCoeff
  rw [D.c_eq]
  exact hb.repr_kl_self 1

/-- `p_{1,1} = 1`: so `Δ(1) = 0` and `n_1 = 1`. -/
theorem isLeading_one : D.IsLeading 1 0 1 := by
  refine ⟨one_ne_zero, ?_, fun m hm => ?_⟩
  · rw [D.p_one_one, Nat.cast_zero, neg_zero, coeff_one_zero']
  · rw [D.p_one_one]
    by_contra h
    have h0 := (coeff_one_ne_zero_iff m).mp h
    push_cast at hm
    omega

/-! ### Lusztig 14.11 -/

theorem leLR_of_leL {w w' : W} (h : D.leL w w') : D.leLR w w' := by
  unfold KLData.leL at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (Or.inl hbc)

theorem leLR_of_leR {w w' : W} (h : D.leR w w') : D.leLR w w' := by
  unfold KLData.leR at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (Or.inr hbc)

/-- **Lusztig 14.11**: P4, P9 and P10 imply P11. Along a chain from `z'` to `z` the function
`a` decreases weakly (P4); if `a(z') = a(z)` it is constant, and P9 or P10 applies to every
step. -/
theorem P11_of_P4_P9_P10 (h4 : D.P4) (h9 : D.P9) (h10 : D.P10) : D.P11 := by
  intro z z' hle
  unfold KLData.leLR at hle
  induction hle with
  | refl => exact fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail b c hab hbc ih =>
    intro ha
    have h1 : D.a b ≤ D.a z' := h4 b z' hab
    have h2 : D.a c ≤ D.a b := h4 c b (Relation.ReflTransGen.single hbc)
    have hzb : D.a z' = D.a b := by omega
    have hbc' : D.a b = D.a c := by omega
    have e1 : D.eqvLR z' b := ih hzb
    have e2 : D.eqvLR b c := by
      rcases hbc with hL | hR
      · have e := h9 c b (Relation.ReflTransGen.single hL) hbc'
        exact ⟨D.leLR_of_leL e.1, D.leLR_of_leL e.2⟩
      · have e := h10 c b (Relation.ReflTransGen.single hR) hbc'
        exact ⟨D.leLR_of_leR e.1, D.leLR_of_leR e.2⟩
    exact ⟨Relation.ReflTransGen.trans e1.1 e2.1, Relation.ReflTransGen.trans e2.2 e1.2⟩

end KLData

/-- **A Kazhdan–Lusztig datum exists exactly when `(W, S, L)` is bounded.** -/
theorem nonempty_klData_iff (hb : HeckeBasis cs L H) :
    Nonempty (KLData hb) ↔ ∃ N : ℕ, hb.IsBound N :=
  ⟨fun ⟨D⟩ => D.bounded, fun ⟨_, hN⟩ => ⟨hb.klData hN⟩⟩

/-- **In finite rank the Kazhdan–Lusztig datum exists**: `(W, S, L)` is bounded by the theorem
of Chen and Hu. -/
theorem nonempty_klData [Finite B] (hb : HeckeBasis cs L H) : Nonempty (KLData hb) :=
  ⟨hb.klData hb.isBound_nL⟩

end LusztigBound
