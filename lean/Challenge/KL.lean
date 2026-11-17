/-
Fifth challenge file for `comparator`: the Kazhdan–Lusztig basis and Lusztig's **a**-function,
after

  G. Lusztig, *Hecke algebras with unequal parameters*, CRM Monograph Series 18 (2003),
  §4 (the bar involution), Theorem 5.2 (the basis `c_w`), Lemma 13.5 and 13.6 (the
  **a**-function).

The paper of Chen and Hu (arXiv:2503.06432v10) states in its abstract that Lusztig's
**a**-function of a Coxeter group of finite rank is bounded; this follows from their
Theorem 1.3 by Lusztig's Lemma 13.5. With Conjecture 1.1 (see `Challenge/Sharp.lean`) the bound
is `N_L(W)`, which for `L = ℓ` is the bound asked for by Xi.

Notation: `𝒜 = ℤ[v, v⁻¹]`, `¯ : 𝒜 → 𝒜` is the ring involution with `v̄ = v⁻¹`,
`𝒜_{<0} = v⁻¹ ℤ[v⁻¹]`. For a Hecke algebra `H` of `(W, S, L)` with standard basis `T_w`:

* a *bar involution* is a ring homomorphism `θ : H → H` which is semilinear with respect to `¯`
  and maps `T_s` to `T_s⁻¹` for `s ∈ S` (`HeckeBasis.IsBar`);
* a *Kazhdan–Lusztig basis* is a family `(c_w)` with `θ(c_w) = c_w` and `c_w ≡ T_w` modulo
  `⊕_y 𝒜_{<0} T_y` (`HeckeBasis.IsKL`);
* `hb.stdCoeff h y` is the coefficient of `T_y` in `h ∈ H` (`HeckeBasis.stdCoeff`);
* the structure constants `h_{x,y,z}` are given by `c_x c_y = ∑_z h_{x,y,z} c_z`. Below, an
  expansion `c_x c_y = ∑_z l_z c_z` is a finitely supported family `l : W →₀ 𝒜`.

The statements depend on `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/KL.lean` and
`LusztigBound/Defs/Conjecture.lean` (for `N_L(W)`). `Solution/KL.lean` must prove the very same
statements.
-/
import LusztigBound.Defs.KL
import LusztigBound.Defs.Conjecture

open scoped LaurentPolynomial

universe u v w

/-- **The bar involution** (Lusztig, 4.1). There is exactly one ring homomorphism `¯ : H → H`
which is semilinear with respect to `¯ : 𝒜 → 𝒜` and maps `T_s` to `T_s⁻¹` for every `s ∈ S`. -/
theorem LusztigBound.bar_involution {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    ∃! θ : H →+* H, hb.IsBar θ := by
  sorry

/-- **The bar involution is an involution** (Lusztig, 4.1). -/
theorem LusztigBound.bar_involution_involutive {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (θ : H →+* H) (hθ : hb.IsBar θ) (h : H) : θ (θ h) = h := by
  sorry

/-- **The Kazhdan–Lusztig basis** (Lusztig, Theorem 5.2). For every `w ∈ W` there is a unique
element `c_w ∈ H` with `c̄_w = c_w` and `c_w ≡ T_w` modulo `H_{<0} = ⊕_y 𝒜_{<0} T_y`. -/
theorem LusztigBound.kl_basis {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (θ : H →+* H)
    (hθ : hb.IsBar θ) : ∃! c : W → H, hb.IsKL θ c := by
  sorry

/-- **Triangularity** (Lusztig, Theorem 5.2(a), with lengths instead of the Bruhat order): the
coefficient of `T_w` in `c_w` is `1`, and every other `T_y` occurring in `c_w` has
`ℓ(y) < ℓ(w)`. -/
theorem LusztigBound.kl_basis_triangular {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (θ : H →+* H) (hθ : hb.IsBar θ) (c : W → H) (hc : hb.IsKL θ c) (w : W) :
    hb.stdCoeff (c w) w = 1 ∧
      ∀ y : W, hb.stdCoeff (c w) y ≠ 0 → y = w ∨ cs.length y < cs.length w := by
  sorry

/-- **The `c_w` form a basis** of the `𝒜`-module `H`: every `h ∈ H` has a unique expansion
`h = ∑_z l_z c_z` with a finitely supported family `l`. -/
theorem LusztigBound.kl_basis_is_basis {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (θ : H →+* H) (hθ : hb.IsBar θ) (c : W → H) (hc : hb.IsKL θ c) (h : H) :
    ∃! l : W →₀ ℤ[T;T⁻¹], h = Finsupp.linearCombination ℤ[T;T⁻¹] c l := by
  sorry

/-- **Lusztig, Lemma 13.5(b).** If `N` is a bound for `(W, S, L)`, then
`v^{-N} h_{x,y,z} ∈ ℤ[v⁻¹]`: if `c_x c_y = ∑_z l_z c_z` and `v^n` occurs in `l_z`, then
`n ≤ N`. -/
theorem LusztigBound.lemma_13_5 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (θ : H →+* H)
    (hθ : hb.IsBar θ) (c : W → H) (hc : hb.IsKL θ c) {N : ℕ} (hN : hb.IsBound N) {x y : W}
    {l : W →₀ ℤ[T;T⁻¹]} (hl : c x * c y = Finsupp.linearCombination ℤ[T;T⁻¹] c l) {z : W}
    {n : ℤ} (h : (l z).coeff n ≠ 0) : n ≤ (N : ℤ) := by
  sorry

/-- **A bound for the `f_{x,y,z}` is the same as a bound for the `h_{x,y,z}`** (Lusztig,
Lemma 13.5(b), and its converse): `N` is a bound for `(W, S, L)` if and only if
`v^{-N} h_{x,y,z} ∈ ℤ[v⁻¹]` for all `x, y, z`. -/
theorem LusztigBound.bound_iff_kl_bound {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (θ : H →+* H) (hθ : hb.IsBar θ) (c : W → H) (hc : hb.IsKL θ c) (N : ℕ) :
    hb.IsBound N ↔
      ∀ (x y : W) (l : W →₀ ℤ[T;T⁻¹]),
        c x * c y = Finsupp.linearCombination ℤ[T;T⁻¹] c l →
          ∀ (z : W) (n : ℤ), (l z).coeff n ≠ 0 → n ≤ (N : ℤ) := by
  sorry

/-- **The bound for the `h_{x,y,z}`** in finite rank: if `c_x c_y = ∑_z l_z c_z` and `v^n` occurs
in `l_z`, then `n ≤ N_L(W)`. -/
theorem LusztigBound.a_function_bound {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w)
    [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (θ : H →+* H)
    (hθ : hb.IsBar θ) (c : W → H) (hc : hb.IsKL θ c) {x y : W} {l : W →₀ ℤ[T;T⁻¹]}
    (hl : c x * c y = Finsupp.linearCombination ℤ[T;T⁻¹] c l) {z : W} {n : ℤ}
    (h : (l z).coeff n ≠ 0) : n ≤ (LusztigBound.nL cs L : ℤ) := by
  sorry

/-- **Lusztig's a-function is bounded by `N_L(W)`** (Lusztig, 13.6, with Conjecture 13.4; for
`L = ℓ` this is the bound asked for by Xi). For a positively weighted Coxeter group of finite
rank there is a function `a : W → ℕ` such that, for every `z ∈ W`: `h_{x,y,z} ∈ v^{a(z)} ℤ[v⁻¹]`
for all `x, y`; the term `v^{a(z)}` occurs in some `h_{x,y,z}`; and `a(z) ≤ N_L(W)`. (The first
two properties determine `a`.) Moreover the bound is attained: `a(z) = N_L(W)` for some `z`, so
`max_z a(z) = N_L(W)`. -/
theorem LusztigBound.a_function {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w)
    [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (θ : H →+* H)
    (hθ : hb.IsBar θ) (c : W → H) (hc : hb.IsKL θ c) :
    ∃ a : W → ℕ,
      (∀ (x y : W) (l : W →₀ ℤ[T;T⁻¹]),
        c x * c y = Finsupp.linearCombination ℤ[T;T⁻¹] c l →
          ∀ (z : W) (n : ℤ), (l z).coeff n ≠ 0 → n ≤ (a z : ℤ)) ∧
      (∀ z : W, ∃ (x y : W) (l : W →₀ ℤ[T;T⁻¹]),
        c x * c y = Finsupp.linearCombination ℤ[T;T⁻¹] c l ∧ (l z).coeff (a z : ℤ) ≠ 0) ∧
      (∀ z : W, a z ≤ LusztigBound.nL cs L) ∧ ∃ z : W, a z = LusztigBound.nL cs L := by
  sorry
