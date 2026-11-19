/-
Thirteenth challenge file for `comparator`: signed weights, and the weights of deletion
sequences.

Signed weights (`LusztigBound/Defs/Signed.lean`): for a positive weight function `L` and a
character `ε : W → {±1}`, `SignedHeckeBasis cs L ε H` is a Hecke algebra for the weights
`L'(s) = ε(s) L(s)`.

* `exists_signedHeckeBasis`: such an algebra exists.
* `signed_structConst`: its structure constants are `ε(x) ε(y) ε(z) f_{x,y,z}`, where `f_{x,y,z}`
  are the structure constants for `L` (in any Hecke algebra of `(W, S, L)`).
* `signed_local_bound`: the local sharp bound holds for them: if `x ∈ W_I`, `y ∈ W_J` and `v^n`
  occurs in `f_{x,y,z}`, then `n ≤ L(w_K)` for the longest element `w_K` of some finite `W_K`,
  `K ⊆ I ∩ J`.

Deletion sequences (`LusztigBound/Defs/Deletion.lean`; the index set of the expansion (1.2)):

* `deletion_weight_le`: for a reduced word `ω` and a deletion sequence `I` for `(x, ω)`, the
  weight `∑_{i ∈ I} L(s_i)` is at most `L(w_K)` for the longest element `w_K` of some finite
  `W_K`.
* `deletion_weight_longest`: for a reduced word `ω` of the longest element `w` of `W_K`, all
  positions form a deletion sequence for `(w, ω)`, and its weight is `L(w)`.

The index set of (1.2) does not depend on `L`, so these two statements, for all positive `L`,
are the support-function form of the inclusion of Newton polytopes for the multiparameter
structure constants; the translation to multiparameter Hecke algebras is not formalized.

The statements depend on `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Signed.lean`,
`LusztigBound/Defs/Deletion.lean` and `LusztigBound/Defs/Conjecture.lean` (parabolic subgroups,
longest elements). `Solution/Weights.lean` must prove the very same statements.
-/
import LusztigBound.Defs.Signed
import LusztigBound.Defs.Deletion
import LusztigBound.Defs.Conjecture

open scoped LaurentPolynomial

universe u v w w'

/-- A Hecke algebra for signed weights exists. -/
theorem LusztigBound.exists_signedHeckeBasis {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (ε : W →* ℤˣ) :
    ∃ (H : Type v) (_ : Ring H) (_ : Algebra ℤ[T;T⁻¹] H),
      Nonempty (LusztigBound.SignedHeckeBasis cs L ε H) := by
  sorry

/-- The structure constants for the weights `ε L` are `ε(x) ε(y) ε(z) f_{x,y,z}`. -/
theorem LusztigBound.signed_structConst {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (ε : W →* ℤˣ) (H' : Type w') [Ring H'] [Algebra ℤ[T;T⁻¹] H']
    (hbs : LusztigBound.SignedHeckeBasis cs L ε H') (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) (x y z : W) :
    hbs.structConst x y z = (((ε x * ε y * ε z : ℤˣ) : ℤ)) • hb.structConst x y z := by
  sorry

/-- The local sharp bound for the weights `ε L`. -/
theorem LusztigBound.signed_local_bound {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (ε : W →* ℤˣ) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hbs : LusztigBound.SignedHeckeBasis cs L ε H) {I J : Set B} {x y z : W}
    (hx : x ∈ LusztigBound.parabolic cs I) (hy : y ∈ LusztigBound.parabolic cs J) {n : ℤ}
    (h : (hbs.structConst x y z).coeff n ≠ 0) :
    ∃ (K : Set B) (w : W), K ⊆ I ∩ J ∧ (LusztigBound.parabolic cs K : Set W).Finite ∧
      LusztigBound.IsLongest cs K w ∧ n ≤ (L w : ℤ) := by
  sorry

/-- The weight of a deletion sequence is at most `L(w_K)` for some finite `W_K`. -/
theorem LusztigBound.deletion_weight_le {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (x : W)
    (ω : List B) (hω : cs.IsReduced ω) (I : Finset ℕ)
    (hI : LusztigBound.IsDeletionSequence cs x ω I) :
    ∃ (K : Set B) (w : W), (LusztigBound.parabolic cs K : Set W).Finite ∧
      LusztigBound.IsLongest cs K w ∧
      ∑ i ∈ I, (ω[i]?).elim 0 (fun b => L (cs.simple b)) ≤ L w := by
  sorry

/-- For a reduced word of the longest element `w` of `W_K`, all positions form a deletion
sequence, of weight `L(w)`. -/
theorem LusztigBound.deletion_weight_longest {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    {K : Set B} {w : W} (hw : LusztigBound.IsLongest cs K w) (ω : List B) (hω : cs.IsReduced ω)
    (hw' : cs.wordProd ω = w) :
    LusztigBound.IsDeletionSequence cs w ω (Finset.range ω.length) ∧
      ∑ i ∈ Finset.range ω.length, (ω[i]?).elim 0 (fun b => L (cs.simple b)) = L w := by
  sorry
