/-
Third challenge file for `comparator`: the statements of

  Xiaoyu Chen, Hongsheng Hu,
  *Boundedness of Lusztig's a-function for Coxeter groups of finite rank*,
  arXiv:2503.06432v10,

about the value of the bound: the constant `N'_L(W) = N'(W) L_m` of §1.2, the facts on
`N_L(W)` and `N'(W)` used in §1.1 and §5 (every bound is at least `N_L(W)`, the finite case,
`N(W) ≤ N'(W)`), the second half of Example 5.3 (`N(W) = 6`, hence `N'(W) > N(W)`), and the
remark of Appendix A that the weight of a reflection is well defined.

The statements depend on `LusztigBound/Defs/Hecke.lean` (weight functions, Hecke algebra, bound),
`LusztigBound/Defs/Conjecture.lean` (parabolic subgroups, longest elements, `N_L(W)`,
Conjecture 1.1), `LusztigBound/Defs/TitsCone.lean` with `LusztigBound/Defs/GeomRep.lean`
(intersecting sets), `LusztigBound/Defs/Bound.lean` (the number `N'(W)`) and
`LusztigBound/Defs/Example53.lean` (the Coxeter matrix of Example 5.3).
`Solution/Bounds.lean` must prove the very same statements.
-/
import LusztigBound.Defs.Bound
import LusztigBound.Defs.Conjecture
import LusztigBound.Defs.Example53

open scoped LaurentPolynomial

universe u v w

/-- **The number `N'(W)`** (§1.2, §5). For a Coxeter group of finite rank,
`N'(W) = max {|𝔔| | 𝔔 is intersecting}` is well defined: some intersecting set has `N'(W)`
elements, and every intersecting set has at most `N'(W)` elements (in particular it is
finite). -/
theorem LusztigBound.nPrime_spec {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) :
    (∃ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))),
        LusztigBound.IsIntersecting cs 𝔔 ∧ 𝔔.encard = LusztigBound.nPrime cs) ∧
      ∀ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))),
        LusztigBound.IsIntersecting cs 𝔔 → 𝔔.encard ≤ LusztigBound.nPrime cs := by
  sorry

/-- **Theorem 1.3 with its constant** (§1.2). `N'_L(W) = N'(W) L_m` is a bound, where
`L_m = max {L(s) | s ∈ S}`. It is stated for every `m` with `L(s) ≤ m` for all `s ∈ S`; `m = L_m`
gives the constant of the paper. -/
theorem LusztigBound.theorem_1_3_explicit {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) {m : ℕ} (hm : ∀ i : B, L (cs.simple i) ≤ m)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    hb.IsBound (LusztigBound.nPrime cs * m) := by
  sorry

/-- **The naive degree bound** (from the expansion (1.2)): if `v^n` occurs in `f_{x,y,z}`, then
`n ≤ L(y)`. -/
theorem LusztigBound.degree_le_weight {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) {x y z : W} {n : ℤ}
    (h : (hb.structConst x y z).coeff n ≠ 0) : n ≤ (L y : ℤ) := by
  sorry

/-- **The coefficient `f_{w_I,w_I,w_I}`.** Let `x` be a longest element of a standard parabolic
subgroup `W_I`. Then `f_{x,x,x}` has degree `L(x)` and leading coefficient `1`. -/
theorem LusztigBound.longest_coefficient {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    {I : Set B} {x : W} (hx : LusztigBound.IsLongest cs I x) :
    (hb.structConst x x x).coeff (L x : ℤ) = 1 ∧
      ∀ n : ℤ, (hb.structConst x x x).coeff n ≠ 0 → n ≤ (L x : ℤ) := by
  sorry

/-- **Every bound is at least `N_L(W)`** (§5: "any upper bound … is `≥ N(W)`"). So the bound of
Conjecture 1.1 cannot be improved, and the conjecture says that the least bound is `N_L(W)`. -/
theorem LusztigBound.bound_ge_nL {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w)
    [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) {N : ℕ}
    (h : hb.IsBound N) : LusztigBound.nL cs L ≤ N := by
  sorry

/-- **§5:** `N(W) ≤ N'(W)`, where `N(W) = N_ℓ(W)`. -/
theorem LusztigBound.section_5_nL_le_nPrime {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W) :
    LusztigBound.nL cs (LusztigBound.WeightFunction.ofLength cs) ≤ LusztigBound.nPrime cs := by
  sorry

/-- **Conjecture 1.1 for finite Coxeter groups** (§1.1, quoted from Lusztig, Lemma 13.3): if
`W` is finite, then `N_L(W)` is a bound. -/
theorem LusztigBound.conjecture_1_1_finite {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] [Finite W] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) : hb.IsBound (LusztigBound.nL cs L) := by
  sorry

/-- **§5.1:** if `(W, S)` is of finite type, then `N'(W) = N(W)`. -/
theorem LusztigBound.section_5_1_eq {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] [Finite W] (cs : CoxeterSystem M W) :
    LusztigBound.nPrime cs = LusztigBound.nL cs (LusztigBound.WeightFunction.ofLength cs) := by
  sorry

/-- **Example 5.3:** for the Coxeter group with the Coxeter matrix `LusztigBound.M53`,
`N(W) = 6`. -/
theorem LusztigBound.example_5_3_nL {W : Type v} [Group W]
    (cs : CoxeterSystem LusztigBound.M53 W) :
    LusztigBound.nL cs (LusztigBound.WeightFunction.ofLength cs) = 6 := by
  sorry

/-- **Example 5.3:** for this group `N'(W) > N(W)`. -/
theorem LusztigBound.example_5_3_strict {W : Type v} [Group W]
    (cs : CoxeterSystem LusztigBound.M53 W) :
    LusztigBound.nL cs (LusztigBound.WeightFunction.ofLength cs) < LusztigBound.nPrime cs := by
  sorry

/-- **Appendix A:** `L'(w s w⁻¹) := L(s)` is a well defined function on the set of reflections:
if `w s w⁻¹ = s'` for simple reflections `s, s'`, then `L(s) = L(s')`. -/
theorem LusztigBound.appendix_A_weight {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    {i j : B} {x : W} (h : x * cs.simple i * x⁻¹ = cs.simple j) :
    L (cs.simple i) = L (cs.simple j) := by
  sorry
