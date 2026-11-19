/-
Solution file for `comparator`: the statements of `Challenge/Weights.lean`, proved in
`LusztigBound/Extensions/Signed.lean` and `LusztigBound/Extensions/DeletionWeight.lean`.
-/
import LusztigBound.Extensions.Signed
import LusztigBound.Extensions.DeletionWeight

open scoped LaurentPolynomial

universe u v w w'

/-- A Hecke algebra for signed weights exists. -/
theorem LusztigBound.exists_signedHeckeBasis {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (ε : W →* ℤˣ) :
    ∃ (H : Type v) (_ : Ring H) (_ : Algebra ℤ[T;T⁻¹] H),
      Nonempty (LusztigBound.SignedHeckeBasis cs L ε H) :=
  LusztigBound.SignedHeckeBasis.exists cs L ε

/-- The structure constants for the weights `ε L` are `ε(x) ε(y) ε(z) f_{x,y,z}`. -/
theorem LusztigBound.signed_structConst {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (ε : W →* ℤˣ) (H' : Type w') [Ring H'] [Algebra ℤ[T;T⁻¹] H']
    (hbs : LusztigBound.SignedHeckeBasis cs L ε H') (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) (x y z : W) :
    hbs.structConst x y z = (((ε x * ε y * ε z : ℤˣ) : ℤ)) • hb.structConst x y z :=
  LusztigBound.SignedHeckeBasis.structConst_eq_sign hbs hb x y z

/-- The local sharp bound for the weights `ε L`. -/
theorem LusztigBound.signed_local_bound {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (ε : W →* ℤˣ) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hbs : LusztigBound.SignedHeckeBasis cs L ε H) {I J : Set B} {x y z : W}
    (hx : x ∈ LusztigBound.parabolic cs I) (hy : y ∈ LusztigBound.parabolic cs J) {n : ℤ}
    (h : (hbs.structConst x y z).coeff n ≠ 0) :
    ∃ (K : Set B) (w : W), K ⊆ I ∩ J ∧ (LusztigBound.parabolic cs K : Set W).Finite ∧
      LusztigBound.IsLongest cs K w ∧ n ≤ (L w : ℤ) :=
  hbs.local_bound hx hy h

/-- The weight of a deletion sequence is at most `L(w_K)` for some finite `W_K`. -/
theorem LusztigBound.deletion_weight_le {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (x : W)
    (ω : List B) (hω : cs.IsReduced ω) (I : Finset ℕ)
    (hI : LusztigBound.IsDeletionSequence cs x ω I) :
    ∃ (K : Set B) (w : W), (LusztigBound.parabolic cs K : Set W).Finite ∧
      LusztigBound.IsLongest cs K w ∧
      ∑ i ∈ I, (ω[i]?).elim 0 (fun b => L (cs.simple b)) ≤ L w :=
  LusztigBound.posWeight_le_of_isDeletionSequence cs L x ω hω I hI

/-- For a reduced word of the longest element `w` of `W_K`, all positions form a deletion
sequence, of weight `L(w)`. -/
theorem LusztigBound.deletion_weight_longest {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    {K : Set B} {w : W} (hw : LusztigBound.IsLongest cs K w) (ω : List B) (hω : cs.IsReduced ω)
    (hw' : cs.wordProd ω = w) :
    LusztigBound.IsDeletionSequence cs w ω (Finset.range ω.length) ∧
      ∑ i ∈ Finset.range ω.length, (ω[i]?).elim 0 (fun b => L (cs.simple b)) = L w :=
  LusztigBound.isDeletionSequence_range_of_isLongest cs L hw ω hω hw'
