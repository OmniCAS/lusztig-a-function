/-
Eleventh challenge file for `comparator`: Lusztig's auxiliary statement `P̃` fails for the Coxeter
group of type `B₂` with weights `1, 2`.

Let `(W, S)` be of type `B₂` (Mathlib's `CoxeterMatrix.B 2`: `S = {s₀, s₁}`, `m(s₀, s₁) = 4`),
write `s = s₀`, `t = s₁`, and let `L(s) = 1`, `L(t) = 2`.

* `exists_weightFunction_B₂`: such a weight function exists.
* `nonempty_klData_B₂`: every Hecke algebra of `B₂` has its Kazhdan–Lusztig datum.
* `aFun_B₂`: the values of Lusztig's **a**-function on the eight elements
  `1, s, t, st, ts, sts, tst, stst` are `0, 1, 2, 2, 2, 2, 3, 6`.
* `ptilde_witness_B₂`: for `x = sts`, `y = z = st`, `z' = tst` one has `a(z) = 2`, `a(z') = 3`,
  `γ_{x,y,z⁻¹} = 1` (the coefficient of `v^{a(z)}` in `h_{x,y,z}`), `z' ←_L z`, and the
  coefficient of `v^{a(z)}` in `h_{x',y,z'}` is `0` for every `x'`.
* `not_ptilde_B₂`: so `P̃` (`KLData.Ptilde`, Lusztig 14.3) does not hold.

The statements hold for every group `W` with a Coxeter system of type `B₂`, every such weight
function, every Hecke algebra `H` and its Kazhdan–Lusztig datum `D`; the first two make them
non-vacuous (a Coxeter system of type `B₂` is `(CoxeterMatrix.B 2).toCoxeterSystem`, and a Hecke
algebra is given by `LusztigBound.exists_heckeBasis`).

The statements depend on `LusztigBound/Defs/Hecke.lean` and `LusztigBound/Defs/Cells.lean` (the
Kazhdan–Lusztig datum and `P̃`). `Solution/CounterexampleB2.lean` must prove the very same
statements.
-/
import LusztigBound.Defs.Cells

open scoped LaurentPolynomial

universe v w

/-- Weights `L(s₀) = 1`, `L(s₁) = 2` on `B₂` exist. -/
theorem LusztigBound.exists_weightFunction_B₂ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) :
    ∃ L : LusztigBound.WeightFunction cs, L (cs.simple 0) = 1 ∧ L (cs.simple 1) = 2 := by
  sorry

/-- Every Hecke algebra of `B₂` (for any weights) has its Kazhdan–Lusztig datum. -/
theorem LusztigBound.nonempty_klData_B₂ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    Nonempty (LusztigBound.KLData hb) := by
  sorry

/-- The **a**-function of `B₂` with `L(s) = 1`, `L(t) = 2` on `1, s, t, st, ts, sts, tst, stst`. -/
theorem LusztigBound.aFun_B₂ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.a 1 = 0 ∧ D.a (cs.simple 0) = 1 ∧ D.a (cs.simple 1) = 2 ∧
      D.a (cs.simple 0 * cs.simple 1) = 2 ∧ D.a (cs.simple 1 * cs.simple 0) = 2 ∧
      D.a (cs.simple 0 * cs.simple 1 * cs.simple 0) = 2 ∧
      D.a (cs.simple 1 * cs.simple 0 * cs.simple 1) = 3 ∧
      D.a (cs.simple 0 * cs.simple 1 * cs.simple 0 * cs.simple 1) = 6 := by
  sorry

/-- The instance `x = sts`, `y = z = st`, `z' = tst` of `P̃` for `B₂` with `L(s) = 1`,
`L(t) = 2`: the hypotheses of `P̃` hold, its conclusion fails, and `a(z') = a(z) + 1`. -/
theorem LusztigBound.ptilde_witness_B₂ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.a (cs.simple 0 * cs.simple 1) = 2 ∧
      D.a (cs.simple 1 * cs.simple 0 * cs.simple 1) = 3 ∧
      D.gamma (cs.simple 0 * cs.simple 1 * cs.simple 0) (cs.simple 0 * cs.simple 1)
        (cs.simple 0 * cs.simple 1)⁻¹ = 1 ∧
      D.arrowL (cs.simple 1 * cs.simple 0 * cs.simple 1) (cs.simple 0 * cs.simple 1) ∧
      ∀ x' : W, (D.h x' (cs.simple 0 * cs.simple 1)
        (cs.simple 1 * cs.simple 0 * cs.simple 1)).coeff
          (D.a (cs.simple 0 * cs.simple 1) : ℤ) = 0 := by
  sorry

/-- **`P̃` fails** for `B₂` with `L(s₀) = 1`, `L(s₁) = 2`. -/
theorem LusztigBound.not_ptilde_B₂ {W : Type v} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) (L : LusztigBound.WeightFunction cs)
    (hL₀ : L (cs.simple 0) = 1) (hL₁ : L (cs.simple 1) = 2)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    ¬D.Ptilde := by
  sorry
