/-
Solution file for `comparator`: the statements of `Challenge/Extensions.lean`, proved in
`LusztigBound/Extensions/Parabolic.lean` and `LusztigBound/Extensions/LocalBound.lean`.
-/
import LusztigBound.Extensions.LocalBound

open scoped LaurentPolynomial

universe u v w

/-- **Standard parabolic subgroups are Coxeter systems** (Bourbaki IV §1.8, Theorem 2): `W_K`,
with the Coxeter matrix `M` restricted to `K`, has a Coxeter system whose simple reflections are
the `s_k`, `k ∈ K`. -/
theorem LusztigBound.parabolic_coxeterSystem {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (K : Set B) :
    ∃ cs' : CoxeterSystem (LusztigBound.restrictMatrix M K) (LusztigBound.parabolic cs K),
      ∀ k : K, ((cs'.simple k : LusztigBound.parabolic cs K) : W) = cs.simple k :=
  ⟨LusztigBound.parabolicSystem cs K, LusztigBound.parabolicSystem_simple cs K⟩

/-- **The local sharp bound.** If `x ∈ W_I`, `y ∈ W_J` and `v^n` occurs in `f_{x,y,z}`, then
`n ≤ L(w_K)` for some finite standard parabolic subgroup `W_K` with `K ⊆ I ∩ J`, `w_K` its longest
element. -/
theorem LusztigBound.local_bound {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) {I J : Set B} {x y z : W}
    (hx : x ∈ LusztigBound.parabolic cs I) (hy : y ∈ LusztigBound.parabolic cs J) {n : ℤ}
    (h : (hb.structConst x y z).coeff n ≠ 0) :
    ∃ (K : Set B) (w : W), K ⊆ I ∩ J ∧ (LusztigBound.parabolic cs K : Set W).Finite ∧
      LusztigBound.IsLongest cs K w ∧ n ≤ (L w : ℤ) :=
  hb.local_bound hx hy h

/-- **The local sharp bound for the pair `(y, z)`.** If `y ∈ W_I`, `z ∈ W_J` and `v^n` occurs in
`f_{x,y,z}`, then `n ≤ L(w_K)` for some finite `W_K` with `K ⊆ I ∩ J`. -/
theorem LusztigBound.local_bound_right {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) {I J : Set B} {x y z : W}
    (hy : y ∈ LusztigBound.parabolic cs I) (hz : z ∈ LusztigBound.parabolic cs J) {n : ℤ}
    (h : (hb.structConst x y z).coeff n ≠ 0) :
    ∃ (K : Set B) (w : W), K ⊆ I ∩ J ∧ (LusztigBound.parabolic cs K : Set W).Finite ∧
      LusztigBound.IsLongest cs K w ∧ n ≤ (L w : ℤ) :=
  hb.local_bound_right hy hz h

/-- **The local sharp bound for the pair `(x, z)`.** If `x ∈ W_I`, `z ∈ W_J` and `v^n` occurs in
`f_{x,y,z}`, then `n ≤ L(w_K)` for some finite `W_K` with `K ⊆ I ∩ J`. -/
theorem LusztigBound.local_bound_left {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) {I J : Set B} {x y z : W}
    (hx : x ∈ LusztigBound.parabolic cs I) (hz : z ∈ LusztigBound.parabolic cs J) {n : ℤ}
    (h : (hb.structConst x y z).coeff n ≠ 0) :
    ∃ (K : Set B) (w : W), K ⊆ I ∩ J ∧ (LusztigBound.parabolic cs K : Set W).Finite ∧
      LusztigBound.IsLongest cs K w ∧ n ≤ (L w : ℤ) :=
  hb.local_bound_left hx hz h

/-- **Bounds in arbitrary rank.** `N` is a bound iff `L(w_I) ≤ N` for every finite standard
parabolic subgroup `W_I`. -/
theorem LusztigBound.isBound_iff_longestWeights_le {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w)
    [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (N : ℕ) :
    hb.IsBound N ↔ ∀ n ∈ LusztigBound.longestWeights cs L, n ≤ N :=
  hb.isBound_iff_longestWeights_le N

/-- `(W, S, L)` is bounded iff the numbers `L(w_I)`, `W_I` finite, are bounded. -/
theorem LusztigBound.bounded_iff_bddAbove_longestWeights {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w)
    [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    (∃ N : ℕ, hb.IsBound N) ↔ BddAbove (LusztigBound.longestWeights cs L) :=
  hb.bounded_iff_bddAbove_longestWeights

/-- **Lusztig's sharp bound in arbitrary rank.** If the numbers `L(w_I)` are bounded, then
`N_L(W) = sup L(w_I)` is the least bound. -/
theorem LusztigBound.sharp_bound_isLeast_of_bddAbove {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w)
    [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (h : BddAbove (LusztigBound.longestWeights cs L)) :
    IsLeast {N : ℕ | hb.IsBound N} (LusztigBound.nL cs L) :=
  hb.sharp_bound_isLeast_of_bddAbove h

/-- The Kazhdan–Lusztig datum (with its **a**-function) exists iff the numbers `L(w_I)` are
bounded. -/
theorem LusztigBound.klData_exists_iff_bddAbove {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w)
    [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    Nonempty (LusztigBound.KLData hb) ↔ BddAbove (LusztigBound.longestWeights cs L) :=
  LusztigBound.KLData.nonempty_iff_bddAbove

/-- **The a-function in arbitrary rank**: its greatest value is `N_L(W)`. -/
theorem LusztigBound.klData_a_isGreatest {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (D : LusztigBound.KLData hb) :
    IsGreatest (Set.range D.a) (LusztigBound.nL cs L) :=
  D.a_isGreatest

/-- **The sandwich property.** If `L(w_I)` is a bound, then `ℓ(x w_I y) = ℓ(x) + ℓ(w_I) + ℓ(y)`
for every `x` without right descents in `I` and every `y` without left descents in `I`. -/
theorem LusztigBound.sandwich_of_isBound {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) {I : Set B} {w : W}
    (hw : LusztigBound.IsLongest cs I w) (hN : hb.IsBound (L w)) {x y : W}
    (hx : ∀ i ∈ I, ¬cs.IsRightDescent x i) (hy : ∀ i ∈ I, ¬cs.IsLeftDescent y i) :
    cs.length (x * w * y) = cs.length x + cs.length w + cs.length y :=
  hb.sandwich_of_isBound hw hN hx hy

/-- **The sandwich property**, a statement about Coxeter groups only: if `L(w_I) ≥ L(w_J)` for
every finite standard parabolic subgroup `W_J`, then `ℓ(x w_I y) = ℓ(x) + ℓ(w_I) + ℓ(y)` for every
`x` without right descents in `I` and every `y` without left descents in `I`. -/
theorem LusztigBound.sandwich {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) {I : Set B} {w : W}
    (hw : LusztigBound.IsLongest cs I w) (hmax : ∀ n ∈ LusztigBound.longestWeights cs L, n ≤ L w)
    {x y : W} (hx : ∀ i ∈ I, ¬cs.IsRightDescent x i) (hy : ∀ i ∈ I, ¬cs.IsLeftDescent y i) :
    cs.length (x * w * y) = cs.length x + cs.length w + cs.length y :=
  LusztigBound.sandwich_of_weights_le cs L hw hmax hx hy
