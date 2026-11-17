/-
Theorem 1.3 of the paper: every positively weighted Coxeter group of finite rank is bounded.
-/
import LusztigBound.Reduction.Hecke
import LusztigBound.Roots.TwoSpherical
import LusztigBound.Ramsey.Theorem15

namespace LusztigBound

open scoped LaurentPolynomial

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

/-- The number of stays of a deletion path along a reduced word is uniformly bounded
(Theorems 1.4 and 1.5 combined). -/
theorem exists_path_bound [Finite B] (cs : CoxeterSystem M W) :
    ∃ K : ℕ, ∀ (ω : List B) (x z : W) (p : ℕ), cs.IsReduced ω → Path cs x ω p z → p ≤ K := by
  obtain ⟨K, hK⟩ := exists_card_bound_of_twoSpherical cs
  refine ⟨K, fun ω x z p hω hp => ?_⟩
  obtain ⟨Q, hQ, hcard, -⟩ := exists_twoSpherical_of_path cs hω hp
  exact hcard ▸ hK Q hQ

/-- **Theorem 1.3.** For any positively weighted Coxeter group `(W, S, L)` of finite rank there
is a constant `N` which is a bound for `(W, S, L)`: for every model `H` of the Hecke algebra,
all structure constants `f_{x,y,z}` satisfy `v^{-N} f_{x,y,z} ∈ ℤ[v⁻¹]`. -/
theorem exists_bound [Finite B] (cs : CoxeterSystem M W) (L : WeightFunction cs) :
    ∃ N : ℕ, ∀ (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H),
      hb.IsBound N := by
  obtain ⟨K, hK⟩ := exists_path_bound cs
  cases nonempty_fintype B
  refine ⟨K * Finset.univ.sup fun i : B => L (cs.simple i), fun H _ _ hb => ?_⟩
  exact hb.isBound_of_path_bound (fun i => Finset.le_sup (f := fun i : B => L (cs.simple i))
    (Finset.mem_univ i)) hK

end LusztigBound
