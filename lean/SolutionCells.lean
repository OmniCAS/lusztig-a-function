/-
Solution file for `comparator`: the statements of `ChallengeCells.lean`, proved in
`LusztigBound/KL/Cells.lean`.
-/
import LusztigBound.KL.Cells

open scoped LaurentPolynomial

universe u v w

/-- **The Kazhdan–Lusztig datum exists exactly when `(W, S, L)` is bounded.** A datum
`D : KLData hb` consists of the bar involution, the Kazhdan–Lusztig basis `c_w`, the structure
constants `h_{x,y,z}` and Lusztig's **a**-function of the Hecke algebra `H`. -/
theorem LusztigBound.klData_exists_iff {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    Nonempty (LusztigBound.KLData hb) ↔ ∃ N : ℕ, hb.IsBound N :=
  LusztigBound.nonempty_klData_iff hb

/-- **In finite rank the Kazhdan–Lusztig datum exists.** So the statements P1–P15, which are
of the form "for every `D : KLData hb`", are not empty for a Coxeter group of finite rank. -/
theorem LusztigBound.klData_exists {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) :
    Nonempty (LusztigBound.KLData hb) :=
  LusztigBound.nonempty_klData hb

/-- **The Kazhdan–Lusztig datum is unique.** The bar involution, the Kazhdan–Lusztig basis, the
structure constants `h_{x,y,z}` and the **a**-function are determined by the Hecke algebra with
its standard basis. So P1–P15 are statements about `(W, S, L)`, not about a choice. -/
theorem LusztigBound.klData_unique {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D D' : LusztigBound.KLData hb) :
    D = D' :=
  LusztigBound.KLData.eq D D'

/-- **The a-function of the datum is bounded by `N_L(W)`** in finite rank. -/
theorem LusztigBound.klData_a_le_nL {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) (D : LusztigBound.KLData hb) (z : W) :
    D.a z ≤ LusztigBound.nL cs L :=
  D.a_le_nL z

/-- **`Δ(z)` and `n_z` are determined by `z`** (Lusztig 14.1(a)): if `p_{1,z}` has the leading
term `n v^{-d}` and also the leading term `n' v^{-d'}`, then `d = d'` and `n = n'`. -/
theorem LusztigBound.klData_leading_unique {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {z : W} {d d' : ℕ} {n n' : ℤ}
    (h : D.IsLeading z d n) (h' : D.IsLeading z d' n') :
    d = d' ∧ n = n' :=
  h.unique h'

/-- **`Δ(1) = 0` and `n_1 = 1`** (Lusztig 14.1): `p_{1,1} = 1`. -/
theorem LusztigBound.klData_leading_one {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.IsLeading 1 0 1 :=
  D.isLeading_one

/-- **Lusztig 14.11**: P4, P9 and P10 imply P11. (A first consequence of the definitions; it
checks that the directions of `≤_L`, `≤_R`, `≤_LR` and of the inequality in P4 fit together.) -/
theorem LusztigBound.p11_of_p4_p9_p10 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (h4 : D.P4) (h9 : D.P9) (h10 : D.P10) :
    D.P11 :=
  D.P11_of_P4_P9_P10 h4 h9 h10
