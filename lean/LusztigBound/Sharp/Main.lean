/-
Lusztig's sharp bound: the main theorem of Q. Tang, *Lusztig's sharp bound for Hecke algebras*,
hexagon:2611.00210, i.e. Conjecture 1.1 of Chen–Hu (Lusztig, Conjecture 13.4).

For a Coxeter group of finite rank with a positive weight function `L`, the number
`N_L(W) = max_I L(w_I)` is a bound for the degrees of the structure constants `f_{x,y,z}`, and it
is the least bound.

The proof follows the paper in §2 (the least bound `D` is attained by some `f_{a,y,y}`; choose
`y` of minimal length), in Lemmas 3.1, 4.1–4.4 (every boundary root of `C(y)` is a fold root of
a path of fold weight `D`) and in §6 (parabolic compression: `D ≤ L(w_J)`). Proposition 5.5
(`y = u w_J` with `u w_J u⁻¹` reduced) is proved by a direct induction, see
`LusztigBound/Sharp/Simple.lean`. The existence of a bound is Theorem 1.3 of Chen–Hu.
-/
import LusztigBound.Sharp.Simple
import LusztigBound.Sharp.Reduction

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u₁ v₁ w₁

variable {B : Type u₁} {W : Type v₁} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w₁} [Ring H] [Algebra ℤ[T;T⁻¹] H]

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-- **Proposition 5.5.** Let `D` be a bound and let `f_{a,y,y}` have degree `D`, with `y` of
minimal length among the elements with this property. Then `y = u w_J` for a finite standard
parabolic subgroup `W_J` with longest element `w_J`, where `u` is the minimal representative of
`u W_J` and `ℓ(u w_J u⁻¹) = 2 ℓ(u) + ℓ(w_J)`. -/
theorem minimalStructure [Finite B] {D : ℕ} (hD : hb.IsBound D) : hb.MinimalStructure D := by
  intro a y htop hmin
  exact exists_parabolic_factorization cs fun γ hγ =>
    simple_of_mem_boundary cs
      (fun γ' hγ' => hb.exists_fold_of_mem_boundary hD htop hmin hγ') hγ

/-- **Lusztig's sharp bound** (Tang, Theorem 1.1): `max deg f_{x,y,z} = N_L(W)`. The number
`N_L(W)` is a bound, and it is the least bound. -/
theorem isLeast_nL [Finite B] : IsLeast {N | hb.IsBound N} (nL cs L) :=
  hb.isLeast_nL_of_minimalStructure fun _ hD => hb.minimalStructure hD.1

/-- `N_L(W)` is a bound. -/
theorem isBound_nL [Finite B] : hb.IsBound (nL cs L) :=
  hb.isLeast_nL.1

/-- The bound `N_L(W)` is attained: for a suitable longest element `x = w_I`, the coefficient of
`v^{N_L(W)}` in `f_{x,x,x}` is `1`. -/
theorem exists_coeff_nL_eq_one [Finite B] :
    ∃ x : W, (hb.structConst x x x).coeff (nL cs L : ℤ) = 1 := by
  obtain ⟨I, w, -, hw, hn⟩ := (isGreatest_nL cs L).1
  exact ⟨w, by rw [← hn]; exact hb.coeff_structConst_longest hw⟩

end HeckeBasis

/-- **Conjecture 1.1** (Lusztig, Conjecture 13.4) holds for every positively weighted Coxeter
group of finite rank. -/
theorem conjecture_1_1_holds [Finite B] (cs : CoxeterSystem M W) (L : WeightFunction cs) :
    Conjecture_1_1.{u₁, v₁, w₁} cs L :=
  fun _ _ _ hb => hb.isBound_nL

end LusztigBound
