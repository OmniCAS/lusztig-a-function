/-
Solution file for `comparator`: the statements of `Challenge/Deductions.lean`, proved in
`LusztigBound/KL/Inverse.lean`, `Ideals.lean`, `TraceKL.lean`, `Leading.lean`, `AValues.lean`
(part A: facts of Lusztig's book), `Deductions.lean` and `ParabolicSub.lean` (part B: Lusztig's
deductions 14.4–14.14). The conjectures P1–P15 themselves are not proved.
-/
import LusztigBound.KL.AValues
import LusztigBound.KL.ParabolicSub

open scoped LaurentPolynomial

universe u v w

/-! ### Part A: facts of the book -/

/-- **Lusztig 13.1(e).** `h_{x,y,z} = h_{y⁻¹,x⁻¹,z⁻¹}`. (The antiautomorphism `T_w ↦ T_{w⁻¹}` of 3.4
maps `c_w` to `c_{w⁻¹}`.) -/
theorem LusztigBound.klData_h_inv {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (x y z : W) :
    D.h x y z = D.h y⁻¹ x⁻¹ z⁻¹ :=
  D.h_inv x y z

/-- **Lusztig 13.1(d).** If `h_{x,y,z} ≠ 0`, then `z ≤_R x` and `z ≤_L y`. (Lemma 8.2: the `c_w`
with `w ≤_L y` span a left ideal.) -/
theorem LusztigBound.klData_le_of_h_ne_zero {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {x y z : W} (h : D.h x y z ≠ 0) :
    D.leR z x ∧ D.leL z y :=
  D.le_of_h_ne_zero h

/-- **Lusztig 8.1.** `w ≤_L w'` if and only if `w⁻¹ ≤_R w'⁻¹`. -/
theorem LusztigBound.klData_leL_inv {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (w w' : W) :
    D.leL w w' ↔ D.leR w⁻¹ w'⁻¹ :=
  D.leL_inv w w'

/-- **Lusztig 8.1.** `w ≤_LR w'` if and only if `w⁻¹ ≤_LR w'⁻¹`. -/
theorem LusztigBound.klData_leLR_inv {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (w w' : W) :
    D.leLR w w' ↔ D.leLR w⁻¹ w'⁻¹ :=
  D.leLR_inv w w'

/-- **Lusztig, Proposition 13.7(a).** `a(1) = 0`. -/
theorem LusztigBound.klData_a_one {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.a 1 = 0 :=
  D.a_one

/-- **Lusztig, Proposition 13.7(b).** If `z ≠ 1`, then `a(z) ≥ min_{s ∈ S} L(s)`: there is `s ∈ S`
with `L(s) ≤ a(z)`. In particular `a(z) > 0`. -/
theorem LusztigBound.klData_a_pos {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {z : W} (hz : z ≠ 1) :
    ∃ i : B, L (cs.simple i) ≤ D.a z :=
  D.a_pos hz

/-- **Lusztig, Proposition 13.8.** If `W` is finite with longest element `w₀`, then `a(w₀) = L(w₀)`
and `a(w) < L(w₀)` for `w ≠ w₀`. -/
theorem LusztigBound.klData_a_longest {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {w₀ : W}
    (h₀ : ∀ w : W, cs.length w ≤ cs.length w₀) :
    D.a w₀ = L w₀ ∧ ∀ w : W, w ≠ w₀ → D.a w < L w₀ :=
  D.a_longest h₀

/-- **Lusztig, Proposition 13.9(a).** `a(z⁻¹) = a(z)`. -/
theorem LusztigBound.klData_a_inv {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (z : W) :
    D.a z⁻¹ = D.a z :=
  D.a_inv z

/-- **Lusztig, Proposition 13.9(b).** `γ_{x,y,z} = γ_{y⁻¹,x⁻¹,z⁻¹}`. -/
theorem LusztigBound.klData_gamma_inv {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (x y z : W) :
    D.gamma x y z = D.gamma y⁻¹ x⁻¹ z⁻¹ :=
  D.gamma_inv x y z

/-- **Lusztig 14.1(a)** (from Proposition 5.4(a)). For every `z`, `p_{1,z} ≠ 0`, and its leading
term is `n_z v^{-Δ(z)}` with `Δ(z) ≥ 0`. So `Δ(z)` and `n_z` are defined for every `z`. -/
theorem LusztigBound.klData_hasLeadingTerms {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) :
    D.HasLeadingTerms :=
  D.hasLeadingTerms

/-- **Lusztig 14.1.** `Δ(z⁻¹) = Δ(z)` and `n_{z⁻¹} = n_z`. Hence `z ∈ 𝒟` implies `z⁻¹ ∈ 𝒟`. -/
theorem LusztigBound.klData_leading_inv {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {z : W} {d : ℕ} {n : ℤ}
    (h : D.IsLeading z d n) :
    D.IsLeading z⁻¹ d n :=
  h.inv

/-- **Lusztig 14.1.** For `z ≠ 1`, `0 < Δ(z) ≤ L(z)`. -/
theorem LusztigBound.klData_leading_le {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) {z : W} (hz : z ≠ 1) {d : ℕ}
    {n : ℤ} (h : D.IsLeading z d n) :
    0 < d ∧ d ≤ L z :=
  h.pos_and_le hz

/-- **Lusztig 14.5(a).** `∑_z h_{x,y,z} p_{1,z} ≡ δ_{xy,1}` modulo `𝒜_{<0} = v⁻¹ ℤ[v⁻¹]`. (Apply
`τ`, the coefficient of `T_1`, to `c_x c_y = ∑_z h_{x,y,z} c_z`.) -/
theorem LusztigBound.klData_trace {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (x y : W) :
    (x * y = 1 → LusztigBound.IsNegative
        ((∑ z ∈ (D.h x y).support, D.h x y z * D.p 1 z) - 1)) ∧
      (x * y ≠ 1 → LusztigBound.IsNegative (∑ z ∈ (D.h x y).support, D.h x y z * D.p 1 z)) :=
  D.trace x y

/-! ### Part B: Lusztig's deductions 14.4–14.14

The deduction 14.11 (P4, P9 and P10 imply P11) is `LusztigBound.p11_of_p4_p9_p10` in
`Challenge/Cells.lean`. -/

/-- **Lusztig 14.4.** `P̃` implies P4. -/
theorem LusztigBound.p4_of_ptilde {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (hP : D.Ptilde) :
    D.P4 :=
  D.P4_of_Ptilde hP

/-- **Lusztig 14.5.** P1 and P3 imply P5. -/
theorem LusztigBound.p5_of_p1_p3 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (h1 : D.P1) (h3 : D.P3) :
    D.P5 :=
  D.P5_of_P1_P3 h1 h3

/-- **Lusztig 14.6.** P2 and P3 imply P6. -/
theorem LusztigBound.p6_of_p2_p3 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (h2 : D.P2) (h3 : D.P3) :
    D.P6 :=
  D.P6_of_P2_P3 h2 h3

/-- **Lusztig 14.7.** P2, P3, P4 and P5 imply P7. -/
theorem LusztigBound.p7_of_p2_p3_p4_p5 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (h2 : D.P2) (h3 : D.P3) (h4 : D.P4)
    (h5 : D.P5) :
    D.P7 :=
  D.P7_of_P2_P3_P4_P5 h2 h3 h4 h5

/-- **Lusztig 14.8.** P7 implies P8. -/
theorem LusztigBound.p8_of_p7 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (h7 : D.P7) :
    D.P8 :=
  D.P8_of_P7 h7

/-- **Lusztig 14.9.** `P̃`, P4 and P8 imply P9. -/
theorem LusztigBound.p9_of_ptilde_p4_p8 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (hP : D.Ptilde) (h4 : D.P4) (h8 : D.P8) :
    D.P9 :=
  D.P9_of_Ptilde_P4_P8 hP h4 h8

/-- **Lusztig 14.10.** P9 implies P10. -/
theorem LusztigBound.p10_of_p9 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (h9 : D.P9) :
    D.P10 :=
  D.P10_of_P9 h9

/-- **Lusztig 14.12.** P3, P4 and P8, for `W` and for its standard parabolic subgroups, imply P12.
The parabolic subgroups are given as in `KLData.P12`: a Coxeter system `(W', S')` with an
injective homomorphism `ι : W' → W` mapping `S'` into `S`, and the weight function `L ∘ ι`. -/
theorem LusztigBound.p12_of_p3_p4_p8 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (h3 : D.P3) (h4 : D.P4) (h8 : D.P8)
    (hpar : ∀ (B' : Type u) (W' : Type v) [Group W'] (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (L' : LusztigBound.WeightFunction cs') (H' : Type w) [Ring H']
      [Algebra ℤ[T;T⁻¹] H'] (hb' : LusztigBound.HeckeBasis cs' L' H')
      (D' : LusztigBound.KLData hb') (f : B' → B) (ι : W' →* W), Function.Injective ι →
      (∀ i : B', ι (cs'.simple i) = cs.simple (f i)) → (∀ y : W', L' y = L (ι y)) →
        D'.P3 ∧ D'.P4 ∧ D'.P8) :
    D.P12 :=
  D.P12_of_P3_P4_P8 h3 h4 h8 hpar

/-- **Lusztig 14.13.** `P̃`, P2, P3, P4, P6, P7 and P8 imply P13.

The book lists the hypotheses `P̃`, P2, P3, P4, P6, P8. Its argument also uses the cyclic
symmetry P7, in the two places where it passes from `γ_{x⁻¹,x,d} ≠ 0` to `γ_{x,d,x⁻¹} ≠ 0` and
from `γ_{u,d,x'⁻¹} ≠ 0` to `γ_{x'⁻¹,u,d} ≠ 0`; it cites P8 there, which gives no such statement.
So P7 is a hypothesis here. (P8 follows from P7 by 14.8.) -/
theorem LusztigBound.p13_of_ptilde_p2_p3_p4_p6_p7_p8 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (hP : D.Ptilde) (h2 : D.P2)
    (h3 : D.P3) (h4 : D.P4) (h6 : D.P6) (h7 : D.P7) (h8 : D.P8) :
    D.P13 :=
  D.P13_of_Ptilde_P2_P3_P4_P6_P7_P8 hP h2 h3 h4 h6 h7 h8

/-- **Lusztig 14.14.** P6 and P13 imply P14. -/
theorem LusztigBound.p14_of_p6_p13 {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (h6 : D.P6) (h13 : D.P13) :
    D.P14 :=
  D.P14_of_P6_P13 h6 h13

/-- **Lusztig 14.3–14.14, together.** `P̃`, P1, P2 and P3 imply P4–P11, P13 and P14. (P12 needs the
same hypotheses for the parabolic subgroups, see `p12_of_p3_p4_p8`.) -/
theorem LusztigBound.p4_p14_of_p1_p2_p3_ptilde {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (D : LusztigBound.KLData hb) (hP : D.Ptilde) (h1 : D.P1)
    (h2 : D.P2) (h3 : D.P3) :
    D.P4 ∧ D.P5 ∧ D.P6 ∧ D.P7 ∧ D.P8 ∧ D.P9 ∧ D.P10 ∧ D.P11 ∧ D.P13 ∧ D.P14 :=
  D.P4_P14_of_P1_P2_P3_Ptilde hP h1 h2 h3
