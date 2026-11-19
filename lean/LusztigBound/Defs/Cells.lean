/-
Statement-level definitions for Lusztig's conjectures **P1–P15**
(G. Lusztig, *Hecke algebras with unequal parameters*, arXiv:math/0208154v2: §8.1, §13.6, §14.1
and Conjectures 14.2), for a weighted Coxeter group `(W, S, L)` which is bounded.

Contents:

* `KLData hb`: the bar involution, the Kazhdan–Lusztig basis `c_w`, its structure constants
  `h_{x,y,z}` and the **a**-function of a Hecke algebra `H` of a bounded `(W, S, L)`;
* `KLData.gamma`, `KLData.p`, `KLData.IsLeading`, `KLData.distinguished`: the integers
  `γ_{x,y,z}`, the elements `p_{y,w}` of `𝒜`, the leading term `n_z v^{-Δ(z)}` of `p_{1,z}`
  and the set `𝒟`;
* `KLData.arrowL`, `arrowR`, `leL`, `leR`, `leLR`, `eqvL`, `eqvR`, `eqvLR`: the relations
  `←_L`, `←_R`, the preorders `≤_L`, `≤_R`, `≤_LR` and the equivalence relations `∼_L`, `∼_R`,
  `∼_LR`, whose classes are the left, right and two-sided cells;
* `KLData.P1`, …, `KLData.P15`: the fifteen conjectures; `KLData.Ptilde`: the auxiliary
  statement `P̃` of Lusztig 14.3;
* `Conjectures_14_2 cs L`: P1–P15 for `(W, S, L)`.

**Nothing is proved in this file, and P1–P15 are not proved in this repository.** The file only
fixes what the statements say; it depends on `LusztigBound/Defs/Hecke.lean`,
`LusztigBound/Defs/KL.lean` and Mathlib. That the datum `KLData hb` exists (exactly when
`(W, S, L)` is bounded, in particular in finite rank) and is unique is proved in
`LusztigBound/KL/Cells.lean` and checked by comparator (`Challenge/Cells.lean`).

What is known (see Chen–Hu, arXiv:2503.06432v10, §1). In the split case `L = ℓ`, and more
generally in the quasisplit case, P1–P15 hold for every bounded `W` (Lusztig, §15 and §16; the
split case uses the positivity of the `h_{x,y,z}` and `p_{y,w}`, which follows from the work of
Elias and Williamson on Soergel bimodules). For general weights they are proved in several
families and open in general. The ring `J` of Lusztig, §18, is defined assuming that `(W, S, L)`
is bounded and that P1–P15 hold.

Lusztig shows in 14.3–14.14 that P4–P14 follow from P1, P2, P3 and the auxiliary statement `P̃`,
and he proves `P̃` in the split case. `P̃` is not one of the conjectures, and it does not hold in
general: it fails for the group of type `B₂` with weights `1, 2` (see `KLData.Ptilde`). These
deductions, which are implications between the statements below, are proved in
`LusztigBound/KL/Deductions.lean` and `LusztigBound/KL/ParabolicSub.lean` and checked by
comparator (`Challenge/Deductions.lean`).

A test of the statements: `scripts/check_p1_p15_small_groups.py` computes the Kazhdan–Lusztig
basis of some small finite groups (types `A₁`, `A₁ × A₁`, `A₂`, `A₃`, `B₂`, `I₂(5)`, `G₂`, with
equal and unequal weights) and evaluates P1–P15 exactly as they are written below. They all hold
there, as they should, and deliberately wrong variants fail.
-/
import LusztigBound.Defs.KL
import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace LusztigBound

open scoped LaurentPolynomial

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-- The **Kazhdan–Lusztig data** of a Hecke algebra `H` of a weighted Coxeter group `(W, S, L)`
which is bounded. It consists of

* the bar involution `¯ : H → H` (`bar`; Lusztig 4.1);
* the Kazhdan–Lusztig basis `(c_w)_{w ∈ W}` (`c`; Lusztig, Theorem 5.2);
* the structure constants `h_{x,y,z} ∈ 𝒜` defined by `c_x c_y = ∑_z h_{x,y,z} c_z` (`h`: for
  `x, y ∈ W`, `h x y` is the finitely supported family `z ↦ h_{x,y,z}`; Lusztig 13.1);
* the hypothesis that `(W, S, L)` is bounded (`bounded`; Lusztig 13.2), which Lusztig assumes
  from 13.6 on and in all of §14;
* Lusztig's **a**-function `a : W → ℕ` (`a`; Lusztig 13.6): `h_{x,y,z} ∈ v^{a(z)} ℤ[v⁻¹]` for
  all `x, y`, and the term `v^{a(z)}` occurs in `h_{x,y,z}` for some `x, y`.

Every field is determined by the conditions imposed on it. So there is at most one such datum
(`KLData.eq`), and there is one exactly when `(W, S, L)` is bounded (`nonempty_klData_iff`), in
particular whenever `S` is finite (`nonempty_klData`); these theorems are in
`LusztigBound/KL/Cells.lean`. A statement of the form "for every `D : KLData hb`" is therefore a
statement about the Kazhdan–Lusztig basis of a bounded `(W, S, L)`. -/
structure KLData (hb : HeckeBasis cs L H) where
  /-- The bar involution `¯ : H → H`. -/
  bar : H →+* H
  /-- `bar` is the bar involution: it is semilinear and maps `T_s` to `T_s⁻¹`. -/
  isBar : hb.IsBar bar
  /-- The Kazhdan–Lusztig basis `c_w`, `w ∈ W`. -/
  c : W → H
  /-- `c` is the Kazhdan–Lusztig basis: `c̄_w = c_w` and `c_w ≡ T_w` modulo `H_{<0}`. -/
  isKL : hb.IsKL bar c
  /-- The structure constants: `h x y z` is `h_{x,y,z} ∈ 𝒜`. -/
  h : W → W → (W →₀ ℤ[T;T⁻¹])
  /-- `c_x c_y = ∑_z h_{x,y,z} c_z`. -/
  mul_eq : ∀ x y : W, c x * c y = Finsupp.linearCombination ℤ[T;T⁻¹] c (h x y)
  /-- `(W, S, L)` is bounded: some `N` satisfies `v^{-N} f_{x,y,z} ∈ ℤ[v⁻¹]` for all `x, y, z`. -/
  bounded : ∃ N : ℕ, hb.IsBound N
  /-- Lusztig's **a**-function. -/
  a : W → ℕ
  /-- `h_{x,y,z} ∈ v^{a(z)} ℤ[v⁻¹]`: if `v^n` occurs in `h_{x,y,z}`, then `n ≤ a(z)`. -/
  a_bound : ∀ (x y z : W) (n : ℤ), (h x y z).coeff n ≠ 0 → n ≤ (a z : ℤ)
  /-- The term `v^{a(z)}` occurs in `h_{x,y,z}` for some `x, y`. -/
  a_attained : ∀ z : W, ∃ x y : W, (h x y z).coeff (a z : ℤ) ≠ 0

namespace KLData

variable {hb : HeckeBasis cs L H} (D : KLData hb)

/-! ### The integers `γ_{x,y,z}`, the leading term of `p_{1,z}`, and the set `𝒟` -/

/-- The integer `γ_{x,y,z}` (Lusztig 13.6(c)): the coefficient of `v^{a(z⁻¹)}` in `h_{x,y,z⁻¹}`.
In Lusztig's form: `h_{x,y,z} = γ_{x,y,z⁻¹} v^{a(z)} + (lower powers of v)`. So `γ_{x,y,z⁻¹}` is
the coefficient of the highest power of `v` that the **a**-function allows in `h_{x,y,z}`; it
may be zero. These integers are the structure constants of the ring `J` of Lusztig, §18. -/
def gamma (x y z : W) : ℤ :=
  (D.h x y z⁻¹).coeff (D.a z⁻¹ : ℤ)

/-- The element `p_{y,w} ∈ 𝒜` (Lusztig 5.3): the coefficient of `T_y` in `c_w`, so that
`c_w = ∑_y p_{y,w} T_y`. One has `p_{w,w} = 1` and `p_{y,w} ∈ 𝒜_{<0}` for `y ≠ w`. -/
noncomputable def p (y w : W) : ℤ[T;T⁻¹] :=
  hb.stdCoeff (D.c w) y

/-- `p_{1,z} = n v^{-d} + (strictly smaller powers of v)` with `n ≠ 0` (Lusztig 14.1(a)). In
Lusztig's notation this says `Δ(z) = d` and `n_z = n`.

For each `z` there is exactly one such pair `(d, n)`. Uniqueness is immediate
(`KLData.IsLeading.unique`); existence means `p_{1,z} ≠ 0` and is a consequence of Lusztig 5.4
(see `HasLeadingTerms`). A relation is used here, instead of functions `Δ` and `n`, so that no
statement below depends on a value chosen for the case `p_{1,z} = 0`. -/
def IsLeading (z : W) (d : ℕ) (n : ℤ) : Prop :=
  n ≠ 0 ∧ (D.p 1 z).coeff (-(d : ℤ)) = n ∧ ∀ m : ℤ, -(d : ℤ) < m → (D.p 1 z).coeff m = 0

/-- Every `p_{1,z}` has a leading term `n_z v^{-Δ(z)}` with `Δ(z) ≥ 0`, `n_z ≠ 0` (Lusztig
14.1(a); it follows from Lusztig 5.4, which gives `p_{1,z} ≠ 0`). This is a known fact, not a
conjecture. It is stated here because the set `𝒟` and the statements P1, P5 refer to `Δ(z)` and
`n_z`. It is proved in `LusztigBound/KL/Leading.lean` (`KLData.hasLeadingTerms`) and checked by
comparator (`klData_hasLeadingTerms` in `Challenge/Deductions.lean`). -/
def HasLeadingTerms : Prop :=
  ∀ z : W, ∃ (d : ℕ) (n : ℤ), D.IsLeading z d n

/-- The set `𝒟 = {z ∈ W | a(z) = Δ(z)}` (Lusztig 14.1): the elements `z` for which the leading
term of `p_{1,z}` is `n_z v^{-a(z)}`. By P1 these are the `z` for which `Δ(z)` is as small as
possible. By P6 they are involutions (the *distinguished involutions*), and by P13 every left
cell contains exactly one of them. -/
def distinguished : Set W :=
  {z | ∃ n : ℤ, D.IsLeading z (D.a z) n}

/-! ### The preorders `≤_L`, `≤_R`, `≤_LR` and the cells (Lusztig 8.1) -/

/-- `w ←_L w'` (Lusztig 8.1): `c_w` occurs in `c_s c_{w'}` for some `s ∈ S`, that is,
`h_{s,w',w} ≠ 0`. -/
def arrowL (w w' : W) : Prop :=
  ∃ i : B, D.h (cs.simple i) w' w ≠ 0

/-- `w ←_R w'` (Lusztig 8.1): `c_w` occurs in `c_{w'} c_s` for some `s ∈ S`, that is,
`h_{w',s,w} ≠ 0`. -/
def arrowR (w w' : W) : Prop :=
  ∃ i : B, D.h w' (cs.simple i) w ≠ 0

/-- `w ≤_L w'` (Lusztig 8.1): there is a chain `w = w_0, w_1, …, w_n = w'`, `n ≥ 0`, with
`w_i ←_L w_{i+1}` for all `i`. This is a preorder on `W`. The span of the `c_w` with
`w ≤_L w'` is the smallest left ideal of `H` which is spanned by a subset of the basis `(c_w)`
and contains `c_{w'}` (Lusztig, Lemma 8.2). -/
def leL : W → W → Prop :=
  Relation.ReflTransGen D.arrowL

/-- `w ≤_R w'` (Lusztig 8.1): there is a chain `w = w_0, w_1, …, w_n = w'` with
`w_i ←_R w_{i+1}` for all `i`. The same as `≤_L`, with right ideals. -/
def leR : W → W → Prop :=
  Relation.ReflTransGen D.arrowR

/-- `w ≤_LR w'` (Lusztig 8.1): there is a chain `w = w_0, w_1, …, w_n = w'` such that for every
`i` either `w_i ←_L w_{i+1}` or `w_i ←_R w_{i+1}`. The same as `≤_L`, with two-sided ideals. -/
def leLR : W → W → Prop :=
  Relation.ReflTransGen fun w w' => D.arrowL w w' ∨ D.arrowR w w'

/-- `w ∼_L w'`: `w ≤_L w'` and `w' ≤_L w`. The equivalence classes are the **left cells**. -/
def eqvL (w w' : W) : Prop :=
  D.leL w w' ∧ D.leL w' w

/-- `w ∼_R w'`: `w ≤_R w'` and `w' ≤_R w`. The equivalence classes are the **right cells**. -/
def eqvR (w w' : W) : Prop :=
  D.leR w w' ∧ D.leR w' w

/-- `w ∼_LR w'`: `w ≤_LR w'` and `w' ≤_LR w`. The equivalence classes are the **two-sided
cells**. -/
def eqvLR (w w' : W) : Prop :=
  D.leLR w w' ∧ D.leLR w' w

/-! ### Conjectures 14.2: the statements P1–P15 -/

/-- **P1.** For any `z ∈ W` we have `a(z) ≤ Δ(z)`.

Written with the relation `IsLeading`: if the leading term of `p_{1,z}` is `n v^{-d}`, then
`a(z) ≤ d`. -/
def P1 : Prop :=
  ∀ (z : W) (d : ℕ) (n : ℤ), D.IsLeading z d n → D.a z ≤ d

/-- **P2.** If `d ∈ 𝒟` and `x, y ∈ W` satisfy `γ_{x,y,d} ≠ 0`, then `x = y⁻¹`. -/
def P2 : Prop :=
  ∀ d ∈ D.distinguished, ∀ x y : W, D.gamma x y d ≠ 0 → x = y⁻¹

/-- **P3.** If `y ∈ W`, there exists a unique `d ∈ 𝒟` such that `γ_{y⁻¹,y,d} ≠ 0`. -/
def P3 : Prop :=
  ∀ y : W, ∃! d : W, d ∈ D.distinguished ∧ D.gamma y⁻¹ y d ≠ 0

/-- **P4.** If `z' ≤_LR z`, then `a(z') ≥ a(z)`. (Hence `a` is constant on every two-sided
cell.) -/
def P4 : Prop :=
  ∀ z z' : W, D.leLR z' z → D.a z ≤ D.a z'

/-- **P5.** If `d ∈ 𝒟`, `y ∈ W` and `γ_{y⁻¹,y,d} ≠ 0`, then `γ_{y⁻¹,y,d} = n_d = ±1`.

Written with the relation `IsLeading`: `d ∈ 𝒟` with `n_d = n` means that the leading term of
`p_{1,d}` is `n v^{-a(d)}`. -/
def P5 : Prop :=
  ∀ (d y : W) (n : ℤ), D.IsLeading d (D.a d) n → D.gamma y⁻¹ y d ≠ 0 →
    D.gamma y⁻¹ y d = n ∧ (n = 1 ∨ n = -1)

/-- **P6.** If `d ∈ 𝒟`, then `d² = 1`. -/
def P6 : Prop :=
  ∀ d ∈ D.distinguished, d * d = 1

/-- **P7.** For any `x, y, z ∈ W` we have `γ_{x,y,z} = γ_{y,z,x}`. -/
def P7 : Prop :=
  ∀ x y z : W, D.gamma x y z = D.gamma y z x

/-- **P8.** Let `x, y, z ∈ W` be such that `γ_{x,y,z} ≠ 0`. Then `x ∼_L y⁻¹`, `y ∼_L z⁻¹`,
`z ∼_L x⁻¹`. -/
def P8 : Prop :=
  ∀ x y z : W, D.gamma x y z ≠ 0 → D.eqvL x y⁻¹ ∧ D.eqvL y z⁻¹ ∧ D.eqvL z x⁻¹

/-- **P9.** If `z' ≤_L z` and `a(z') = a(z)`, then `z' ∼_L z`. -/
def P9 : Prop :=
  ∀ z z' : W, D.leL z' z → D.a z' = D.a z → D.eqvL z' z

/-- **P10.** If `z' ≤_R z` and `a(z') = a(z)`, then `z' ∼_R z`. -/
def P10 : Prop :=
  ∀ z z' : W, D.leR z' z → D.a z' = D.a z → D.eqvR z' z

/-- **P11.** If `z' ≤_LR z` and `a(z') = a(z)`, then `z' ∼_LR z`. -/
def P11 : Prop :=
  ∀ z z' : W, D.leLR z' z → D.a z' = D.a z → D.eqvLR z' z

/-- **P12.** Let `I ⊆ S`. If `y ∈ W_I`, then `a(y)` computed in terms of `W_I` is equal to
`a(y)` computed in terms of `W`.

The parabolic subgroup is given here as a second Coxeter system `(W', S')` with an injective
group homomorphism `ι : W' → W` which maps `S'` into `S` (`S' = {s'_i | i ∈ B'}` and
`ι(s'_i) = s_{f(i)}` for a map `f : B' → B`), and with the weight function `L' = L ∘ ι`. Then `ι`
identifies `(W', S')` with `(W_I, I)` for `I = {s_{f(i)} | i ∈ B'}`, and every `(W_I, I)` arises
in this way. The statement is `a'(y) = a(ι(y))` for `y ∈ W'`, where
`a'` is the **a**-function of a Hecke algebra `H'` of `(W', S', L')`. -/
def P12 : Prop :=
  ∀ (B' : Type u) (W' : Type v) [Group W'] (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W')
    (L' : WeightFunction cs') (H' : Type w) [Ring H'] [Algebra ℤ[T;T⁻¹] H']
    (hb' : HeckeBasis cs' L' H') (D' : KLData hb') (f : B' → B) (ι : W' →* W),
    Function.Injective ι → (∀ i : B', ι (cs'.simple i) = cs.simple (f i)) →
      (∀ y : W', L' y = L (ι y)) → ∀ y : W', D'.a y = D.a (ι y)

/-- **P13.** Any left cell `Γ` of `W` contains a unique element `d ∈ 𝒟`. We have
`γ_{x⁻¹,x,d} ≠ 0` for all `x ∈ Γ`.

The left cell `Γ` is not introduced separately. The statement has two parts: for every `x ∈ W`
there is exactly one `d ∈ 𝒟` with `d ∼_L x`; and whenever `d ∈ 𝒟` and `d ∼_L x`, we have
`γ_{x⁻¹,x,d} ≠ 0`. -/
def P13 : Prop :=
  (∀ x : W, ∃! d : W, d ∈ D.distinguished ∧ D.eqvL d x) ∧
    ∀ x d : W, d ∈ D.distinguished → D.eqvL d x → D.gamma x⁻¹ x d ≠ 0

/-- **P14.** For any `z ∈ W` we have `z ∼_LR z⁻¹`. -/
def P14 : Prop :=
  ∀ z : W, D.eqvLR z z⁻¹

/-- **P15.** Let `v'` be a second indeterminate and let `h'_{x,y,z} ∈ ℤ[v', v'⁻¹]` be obtained
from `h_{x,y,z}` by the substitution `v ↦ v'`. If `x, x', y, w ∈ W` satisfy `a(w) = a(y)`, then
`∑_{y'} h'_{w,x',y'} h_{x,y',y} = ∑_{y'} h_{x,w,y'} h'_{y',x',y}`.

Both sides lie in `ℤ[v, v⁻¹, v', v'⁻¹]`, which is a free module over `𝒜 = ℤ[v, v⁻¹]` with basis
the powers `v'^m`, `m ∈ ℤ`. The identity is written here as the equality of the coefficients of
`v'^m` for every `m`: on the left, the coefficient is `∑_{y'} (h_{w,x',y'})_m h_{x,y',y}`, on the
right it is `∑_{y'} (h_{y',x',y})_m h_{x,w,y'}`, where `(q)_m ∈ ℤ` is the coefficient of `v^m` in
`q ∈ 𝒜`. The sums are finite: `y'` runs over the support of `h_{w,x',·}`, respectively of
`h_{x,w,·}`.

For `v' = v` the identity holds for all `x, x', y, w`: it is the associativity
`(c_x c_w) c_{x'} = c_x (c_w c_{x'})`. P15 says that, up to terms of larger **a**-value, the left
action of `H` and the right action of the copy of `H` in the variable `v'` commute (Lusztig
14.15). -/
def P15 : Prop :=
  ∀ x x' y w : W, D.a w = D.a y → ∀ m : ℤ,
    ∑ y' ∈ (D.h w x').support, (D.h w x' y').coeff m • D.h x y' y =
      ∑ y' ∈ (D.h x w).support, (D.h y' x' y).coeff m • D.h x w y'

/-- **The auxiliary statement `P̃`** (Lusztig 14.3). Let `x, y, z, z' ∈ W` be such that
`γ_{x,y,z⁻¹} ≠ 0` and `z' ←_L z`. Then there exists `x' ∈ W` such that the coefficient of
`v^{a(z)}` in `h_{x',y,z'}` is not zero. (In particular `a(z') ≥ a(z)`.)

Lusztig shows in 14.4–14.14 that P4–P14 follow from P1, P2, P3 and `P̃`, and he proves `P̃` in the
split case (§15). In the quasisplit case (§16) he proves P1–P15 by comparison with a split case,
without `P̃`.

**`P̃` is not one of the conjectures, and it is false in general.** Let `W` be of type `B₂` with
`S = {s, t}`, `L(s) = 1`, `L(t) = 2`, and take `x = sts`, `y = z = st`, `z' = tst`. Then
`h_{sts,st,st} = v² + 2 + v⁻²` and `a(st) = 2`, so `γ_{x,y,z⁻¹} = 1`; and `z' ←_L z` because
`c_t c_{st} = c_{tst} + (v + v⁻¹) c_t`. But the only non-zero `h_{x',st,tst}` are
`h_{t,st,tst} = 1` and `h_{ts,st,tst} = v + v⁻¹`, and neither contains `v²`. (P1–P15 do hold for
this group, which is a quasisplit case: it is the fixed point group of the diagram automorphism
of type `A₃`.) The computation is reproduced by `scripts/check_p1_p15_small_groups.py`, and it is
proved in Lean in `Challenge/CounterexampleB2.lean`; `Challenge/CounterexampleB3.lean` shows that
the weaker statement `P̃₌` (with the hypothesis `a(z') = a(z)` added) fails for `B₃`. So the
deduction of P4–P14 from P1, P2, P3 and `P̃` is a tool for the cases where `P̃` holds, not a
general route. -/
def Ptilde : Prop :=
  ∀ x y z z' : W, D.gamma x y z⁻¹ ≠ 0 → D.arrowL z' z →
    ∃ x' : W, (D.h x' y z').coeff (D.a z : ℤ) ≠ 0

/-- **P1–P15** for the Kazhdan–Lusztig datum `D`. -/
def P1_P15 : Prop :=
  D.P1 ∧ D.P2 ∧ D.P3 ∧ D.P4 ∧ D.P5 ∧ D.P6 ∧ D.P7 ∧ D.P8 ∧ D.P9 ∧ D.P10 ∧ D.P11 ∧ D.P12 ∧
    D.P13 ∧ D.P14 ∧ D.P15

end KLData

/-- **Conjectures 14.2** (Lusztig): the properties P1–P15 hold for the weighted Coxeter group
`(W, S, L)`, that is, for every Hecke algebra `H` of `(W, S, L)` and its Kazhdan–Lusztig datum.
When `(W, S, L)` is not bounded there is no such datum and the statement is empty, in accordance
with Lusztig's standing assumption in §14 that `(W, S, L)` is bounded.

This is the statement, as a proposition. It is not proved in this repository. -/
def Conjectures_14_2 (cs : CoxeterSystem M W) (L : WeightFunction cs) : Prop :=
  ∀ (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H) (D : KLData hb),
    D.P1_P15

end LusztigBound
