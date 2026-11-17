/-
Sixth challenge file for `comparator`: the definitions behind Lusztig's conjectures P1–P15 are
sound.

The conjectures P1–P15 (G. Lusztig, *Hecke algebras with unequal parameters*, Conjectures 14.2)
are stated in `LusztigBound/CellDefs.lean`, for the Kazhdan–Lusztig datum `D : KLData hb` of a
Hecke algebra of a bounded weighted Coxeter group `(W, S, L)`. **They are not proved in this
repository and are not among the statements below.** The statements below say that the
definitions they rest on are sound:

* a datum exists exactly when `(W, S, L)` is bounded, in particular in finite rank, and it is
  unique;
* its **a**-function is bounded by `N_L(W)` in finite rank;
* the integers `Δ(z)` and `n_z` of Lusztig 14.1 are determined by `z`, and `Δ(1) = 0`, `n_1 = 1`;
* P4, P9 and P10 imply P11 (Lusztig 14.11).

The statements depend on `LusztigBound/Defs.lean`, `LusztigBound/KLDefs.lean`,
`LusztigBound/CellDefs.lean` (the datum, the preorders, `γ`, `Δ`, `𝒟`, P1–P15) and
`LusztigBound/ConjectureDefs.lean` (for `N_L(W)`). `SolutionCells.lean` must prove the very same
statements.
-/
import LusztigBound.CellDefs
import LusztigBound.ConjectureDefs

open scoped LaurentPolynomial

universe u v w

/-- **The Kazhdan–Lusztig datum exists exactly when `(W, S, L)` is bounded.** A datum
`D : KLData hb` consists of the bar involution, the Kazhdan–Lusztig basis `c_w`, the structure
constants `h_{x,y,z}` and Lusztig's **a**-function of the Hecke algebra `H`. -/
theorem LusztigBound.klData_exists_iff {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    Nonempty (LusztigBound.KLData hb) ↔ ∃ N : ℕ, hb.IsBound N := by
  sorry

/-- **In finite rank the Kazhdan–Lusztig datum exists.** So the statements P1–P15, which are
of the form "for every `D : KLData hb`", are not empty for a Coxeter group of finite rank. -/
theorem LusztigBound.klData_exists {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) :
    Nonempty (LusztigBound.KLData hb) := by
  sorry

/-- **The Kazhdan–Lusztig datum is unique.** The bar involution, the Kazhdan–Lusztig basis, the
structure constants `h_{x,y,z}` and the **a**-function are determined by the Hecke algebra with
its standard basis. So P1–P15 are statements about `(W, S, L)`, not about a choice. -/
theorem LusztigBound.klData_unique {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D D' : LusztigBound.KLData hb) :
    D = D' := by
  sorry

/-- **The a-function of the datum is bounded by `N_L(W)`** in finite rank. -/
theorem LusztigBound.klData_a_le_nL {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) (D : LusztigBound.KLData hb) (z : W) :
    D.a z ≤ LusztigBound.nL cs L := by
  sorry

/-- **`Δ(z)` and `n_z` are determined by `z`** (Lusztig 14.1(a)): if `p_{1,z}` has the leading
term `n v^{-d}` and also the leading term `n' v^{-d'}`, then `d = d'` and `n = n'`. -/
theorem LusztigBound.klData_leading_unique {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {z : W} {d d' : ℕ} {n n' : ℤ}
    (h : D.IsLeading z d n) (h' : D.IsLeading z d' n') :
    d = d' ∧ n = n' := by
  sorry

/-- **`Δ(1) = 0` and `n_1 = 1`** (Lusztig 14.1): `p_{1,1} = 1`. -/
theorem LusztigBound.klData_leading_one {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.IsLeading 1 0 1 := by
  sorry

/-- **Lusztig 14.11**: P4, P9 and P10 imply P11. (A first consequence of the definitions; it
checks that the directions of `≤_L`, `≤_R`, `≤_LR` and of the inequality in P4 fit together.) -/
theorem LusztigBound.p11_of_p4_p9_p10 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (h4 : D.P4) (h9 : D.P9) (h10 : D.P10) :
    D.P11 := by
  sorry
