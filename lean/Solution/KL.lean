/-
Solution file for `comparator`: the statements of `Challenge/KL.lean`, proved by the development
in `LusztigBound/KL/` (and `LusztigBound/Sharp/` for the bound `N_L(W)`).
-/
import LusztigBound.KL.AFunction

open scoped LaurentPolynomial

universe u v w

/-- **The bar involution** (Lusztig, 4.1). There is exactly one ring homomorphism `¯ : H → H`
which is semilinear with respect to `¯ : 𝒜 → 𝒜` and maps `T_s` to `T_s⁻¹` for every `s ∈ S`. -/
theorem LusztigBound.bar_involution {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) :
    ∃! θ : H →+* H, hb.IsBar θ :=
  ⟨hb.bar, hb.isBar_bar, fun _ hθ => hb.eq_bar_of_isBar hθ⟩

/-- **The bar involution is an involution** (Lusztig, 4.1). -/
theorem LusztigBound.bar_involution_involutive {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (θ : H →+* H) (hθ : hb.IsBar θ) (h : H) : θ (θ h) = h := by
  obtain rfl := hb.eq_bar_of_isBar hθ
  exact hb.bar_bar h

/-- **The Kazhdan–Lusztig basis** (Lusztig, Theorem 5.2). For every `w ∈ W` there is a unique
element `c_w ∈ H` with `c̄_w = c_w` and `c_w ≡ T_w` modulo `H_{<0} = ⊕_y 𝒜_{<0} T_y`. -/
theorem LusztigBound.kl_basis {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (θ : H →+* H)
    (hθ : hb.IsBar θ) : ∃! c : W → H, hb.IsKL θ c := by
  obtain rfl := hb.eq_bar_of_isBar hθ
  exact ⟨hb.kl, hb.isKL_kl, fun _ hc => hb.eq_kl_of_isKL hb.isBar_bar hc⟩

/-- **Triangularity** (Lusztig, Theorem 5.2(a), with lengths instead of the Bruhat order): the
coefficient of `T_w` in `c_w` is `1`, and every other `T_y` occurring in `c_w` has
`ℓ(y) < ℓ(w)`. -/
theorem LusztigBound.kl_basis_triangular {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (θ : H →+* H) (hθ : hb.IsBar θ) (c : W → H) (hc : hb.IsKL θ c) (w : W) :
    hb.stdCoeff (c w) w = 1 ∧
      ∀ y : W, hb.stdCoeff (c w) y ≠ 0 → y = w ∨ cs.length y < cs.length w := by
  obtain rfl := hb.eq_kl_of_isKL hθ hc
  refine ⟨hb.repr_kl_self w, fun y hy => ?_⟩
  by_cases hyw : y = w
  · exact Or.inl hyw
  · exact Or.inr (hb.length_lt_of_repr_kl_ne_zero hy hyw)

/-- **The `c_w` form a basis** of the `𝒜`-module `H`: every `h ∈ H` has a unique expansion
`h = ∑_z l_z c_z` with a finitely supported family `l`. -/
theorem LusztigBound.kl_basis_is_basis {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    (θ : H →+* H) (hθ : hb.IsBar θ) (c : W → H) (hc : hb.IsKL θ c) (h : H) :
    ∃! l : W →₀ ℤ[T;T⁻¹], h = Finsupp.linearCombination ℤ[T;T⁻¹] c l := by
  obtain rfl := hb.eq_kl_of_isKL hθ hc
  refine ⟨hb.klBasis.repr h, (hb.linearCombination_kl_repr h).symm, fun l hl => ?_⟩
  rw [hl, hb.klBasis_repr_linearCombination]

/-- **Lusztig, Lemma 13.5(b).** If `N` is a bound for `(W, S, L)`, then
`v^{-N} h_{x,y,z} ∈ ℤ[v⁻¹]`: if `c_x c_y = ∑_z l_z c_z` and `v^n` occurs in `l_z`, then
`n ≤ N`. -/
theorem LusztigBound.lemma_13_5 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (θ : H →+* H)
    (hθ : hb.IsBar θ) (c : W → H) (hc : hb.IsKL θ c) {N : ℕ} (hN : hb.IsBound N) {x y : W}
    {l : W →₀ ℤ[T;T⁻¹]} (hl : c x * c y = Finsupp.linearCombination ℤ[T;T⁻¹] c l) {z : W}
    {n : ℤ} (h : (l z).coeff n ≠ 0) : n ≤ (N : ℤ) := by
  obtain rfl := hb.eq_kl_of_isKL hθ hc
  rw [hb.eq_klStructConst hl z] at h
  exact hb.le_of_coeff_klStructConst_ne_zero hN h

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
  obtain rfl := hb.eq_kl_of_isKL hθ hc
  constructor
  · intro hN x y l hl z n h
    rw [hb.eq_klStructConst hl z] at h
    exact hb.le_of_coeff_klStructConst_ne_zero hN h
  · intro hall
    refine hb.isBound_of_degLE_klStructConst fun x y z k hk => ?_
    by_contra hne
    have h1 := hall x y (hb.klBasis.repr (hb.kl x * hb.kl y))
      (hb.linearCombination_kl_repr _).symm z k hne
    omega

/-- **The bound for the `h_{x,y,z}`** in finite rank: if `c_x c_y = ∑_z l_z c_z` and `v^n` occurs
in `l_z`, then `n ≤ N_L(W)`. -/
theorem LusztigBound.a_function_bound {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) (H : Type w)
    [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H) (θ : H →+* H)
    (hθ : hb.IsBar θ) (c : W → H) (hc : hb.IsKL θ c) {x y : W} {l : W →₀ ℤ[T;T⁻¹]}
    (hl : c x * c y = Finsupp.linearCombination ℤ[T;T⁻¹] c l) {z : W} {n : ℤ}
    (h : (l z).coeff n ≠ 0) : n ≤ (LusztigBound.nL cs L : ℤ) := by
  obtain rfl := hb.eq_kl_of_isKL hθ hc
  rw [hb.eq_klStructConst hl z] at h
  exact hb.le_of_coeff_klStructConst_ne_zero hb.isBound_nL h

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
  obtain rfl := hb.eq_kl_of_isKL hθ hc
  refine ⟨hb.aFun, fun x y l hl z n h => ?_, fun z => ?_, fun z => hb.aFun_le_nL z,
    hb.exists_aFun_eq_nL⟩
  · rw [hb.eq_klStructConst hl z] at h
    exact hb.le_aFun hb.isBound_nL h
  · obtain ⟨x, y, hxy⟩ := hb.exists_coeff_aFun_ne_zero hb.isBound_nL z
    exact ⟨x, y, hb.klBasis.repr (hb.kl x * hb.kl y), (hb.linearCombination_kl_repr _).symm, hxy⟩
