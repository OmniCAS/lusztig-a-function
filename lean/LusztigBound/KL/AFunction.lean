/-
The Kazhdan–Lusztig basis is a basis, Lusztig's Lemma 13.5, and the **a**-function
(G. Lusztig, *Hecke algebras with unequal parameters*, §5, §13).

* The linear map `T_w ↦ c_w` is bijective (it is unitriangular for the length filtration), so
  `(c_w)` is an `𝒜`-basis of `H` (`klBasis`).
* Let `h_{x,y,z}` be defined by `c_x c_y = ∑_z h_{x,y,z} c_z` (`klStructConst`). If `N` is a
  bound for `(W, S, L)`, then `v^{-N} h_{x,y,z} ∈ ℤ[v⁻¹]` (Lemma 13.5(b),
  `degLE_klStructConst`): the `c_x` are combinations of the `T_y` with coefficients in
  `𝒜_{≤0} = ℤ[v⁻¹]`, and conversely.
* The **a**-function: `a(z)` is the greatest degree of the `h_{x,y,z}`, `x, y ∈ W` (`aFun`). It
  is `≤ N` for every bound `N`; in finite rank `a(z) ≤ N_L(W)` by Lusztig's sharp bound
  (`aFun_le_nL`).
-/
import LusztigBound.KL.Basis
import LusztigBound.Sharp.Main

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-! ### Triangularity of the Kazhdan–Lusztig elements -/

/-- `c_e = 1`. -/
theorem kl_one : hb.kl 1 = 1 := by
  have h := hb.kl_sub_basis_mem_low 1
  rw [cs.length_one] at h
  have h0 : hb.kl 1 - hb.basis 1 = 0 := by
    refine hb.basis.repr.injective (Finsupp.ext fun z => ?_)
    rw [hb.repr_eq_zero_of_mem_low h (Nat.zero_le _), map_zero, Finsupp.zero_apply]
  rw [← hb.basis_one]
  exact sub_eq_zero.mp h0

/-- The coefficient of `T_w` in `c_w` is `1`. -/
theorem repr_kl_self (w : W) : hb.basis.repr (hb.kl w) w = 1 := by
  have h := hb.repr_eq_zero_of_mem_low (hb.kl_sub_basis_mem_low w) (z := w) le_rfl
  rw [map_sub, Finsupp.sub_apply, hb.basis.repr_self, Finsupp.single_eq_same] at h
  exact sub_eq_zero.mp h

/-- If `T_y` occurs in `c_w` and `y ≠ w`, then `ℓ(y) < ℓ(w)`. -/
theorem length_lt_of_repr_kl_ne_zero {w y : W} (h : hb.basis.repr (hb.kl w) y ≠ 0)
    (hne : y ≠ w) : cs.length y < cs.length w := by
  classical
  by_contra hlt
  have h0 := hb.repr_eq_zero_of_mem_low (hb.kl_sub_basis_mem_low w) (z := y) (not_lt.mp hlt)
  rw [map_sub, Finsupp.sub_apply, hb.basis.repr_self, Finsupp.single_apply,
    ite_eq_right (Ne.symm hne), sub_zero] at h0
  exact h h0

/-- The coefficients of `c_w` lie in `𝒜_{≤0} = ℤ[v⁻¹]`. -/
theorem degCoeff_kl (w : W) : hb.DegCoeff (hb.kl w) 0 := fun z => by
  have e : hb.kl w = (hb.kl w - hb.basis w) + hb.basis w := by abel
  rw [e, map_add, Finsupp.add_apply]
  exact (hb.isNegative_repr_kl_sub w z).degLE.add (degCoeff_basis (hb := hb) w z)

/-! ### The map `T_w ↦ c_w` -/

/-- A nonzero element has a term `T_z` of greatest length. -/
theorem exists_max_length {g : H} (hg : g ≠ 0) :
    ∃ z, hb.basis.repr g z ≠ 0 ∧ g ∈ hb.low (cs.length z + 1) := by
  classical
  have hsupp : (hb.basis.repr g).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    exact hg (hb.basis.repr.injective (by rw [h0, map_zero]))
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image _ (fun y => cs.length y) hsupp
  exact ⟨z, Finsupp.mem_support_iff.mp hz, hb.mem_low_of_forall fun y hy =>
    Nat.lt_succ_of_le (hmax y (Finsupp.mem_support_iff.mpr hy))⟩

/-- The linear map `T_w ↦ c_w`. -/
noncomputable def klMap : H →ₗ[ℤ[T;T⁻¹]] H :=
  hb.basis.constr ℤ[T;T⁻¹] hb.kl

theorem klMap_basis (w : W) : hb.klMap (hb.basis w) = hb.kl w :=
  hb.basis.constr_basis _ _ w

theorem klMap_eq (g : H) :
    hb.klMap g = Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl (hb.basis.repr g) := by
  rw [klMap, hb.basis.constr_apply, Finsupp.linearCombination_apply]

theorem klMap_basis_sub_mem_low (k : W) :
    hb.klMap (hb.basis k) - hb.basis k ∈ hb.low (cs.length k) := by
  rw [hb.klMap_basis]
  exact hb.kl_sub_basis_mem_low k

theorem klMap_injective : Function.Injective hb.klMap := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra hne
  obtain ⟨z, hz, hlow⟩ := hb.exists_max_length hne
  have htop := hb.repr_map_of_mem_low hb.klMap hb.klMap_basis_sub_mem_low hlow (z := z) rfl
  rw [hg, map_zero, Finsupp.zero_apply, RingHom.id_apply] at htop
  exact hz htop.symm

theorem low_le_range_klMap : ∀ n : ℕ, hb.low n ≤ LinearMap.range hb.klMap := by
  intro n
  induction n with
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    exact absurd hy (Nat.not_lt_zero _)
  | succ n ih =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' : cs.length y < n + 1 := hy
    have e : hb.basis y = hb.klMap (hb.basis y) - (hb.kl y - hb.basis y) := by
      rw [hb.klMap_basis]
      abel
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (LinearMap.mem_range_self _ _)
      (ih (hb.low_mono (by omega) (hb.kl_sub_basis_mem_low y)))

theorem klMap_surjective : Function.Surjective hb.klMap := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hb.basis.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, rfl⟩
  exact hb.low_le_range_klMap (cs.length w + 1) (hb.basis_mem_low (Nat.lt_succ_self _))

/-- The linear automorphism `T_w ↦ c_w` of `H`. -/
noncomputable def klEquiv : H ≃ₗ[ℤ[T;T⁻¹]] H :=
  LinearEquiv.ofBijective hb.klMap ⟨hb.klMap_injective, hb.klMap_surjective⟩

theorem klEquiv_apply (g : H) : hb.klEquiv g = hb.klMap g := rfl

/-- **The Kazhdan–Lusztig basis** `(c_w)_{w ∈ W}` as a basis of the `𝒜`-module `H`. -/
noncomputable def klBasis : Module.Basis W ℤ[T;T⁻¹] H :=
  hb.basis.map hb.klEquiv

theorem klBasis_apply (w : W) : hb.klBasis w = hb.kl w := by
  rw [klBasis, Module.Basis.map_apply, klEquiv_apply, klMap_basis]

theorem klBasis_repr (h : H) : hb.klBasis.repr h = hb.basis.repr (hb.klEquiv.symm h) := by
  rw [klBasis, Module.Basis.map_repr]
  rfl

theorem linearCombination_kl (l : W →₀ ℤ[T;T⁻¹]) :
    Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl l =
      Finsupp.linearCombination ℤ[T;T⁻¹] hb.klBasis l := by
  have e : (hb.kl : W → H) = hb.klBasis := funext fun w => (hb.klBasis_apply w).symm
  rw [e]

/-- The coefficients of an expansion `h = ∑_z l_z c_z` are the coordinates of `h` in the
Kazhdan–Lusztig basis. -/
theorem klBasis_repr_linearCombination (l : W →₀ ℤ[T;T⁻¹]) :
    hb.klBasis.repr (Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl l) = l := by
  rw [hb.linearCombination_kl, hb.klBasis.repr_linearCombination]

theorem linearCombination_kl_repr (h : H) :
    Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl (hb.klBasis.repr h) = h := by
  rw [hb.linearCombination_kl, hb.klBasis.linearCombination_repr]

/-! ### Degrees in the two bases -/

/-- If the coefficients of `∑_w g_w c_w` in the standard basis have degree `≤ n`, then the
`g_w` have degree `≤ n`: remove a term of greatest length. -/
theorem degLE_repr_of_degLE_repr_klMap {n : ℤ} : ∀ (m : ℕ) (g : H),
    (hb.basis.repr g).support.card = m →
    (∀ z, DegLE (hb.basis.repr (hb.klMap g) z) n) → ∀ z, DegLE (hb.basis.repr g z) n := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro g hm hdeg z
  by_cases hg : g = 0
  · rw [hg, map_zero, Finsupp.zero_apply]
    exact degLE_zero n
  obtain ⟨z₀, hz₀, hlow⟩ := hb.exists_max_length hg
  -- the coefficient of `T_{z₀}` in `g` is the coefficient of `T_{z₀}` in `∑ g_w c_w`
  have htop := hb.repr_map_of_mem_low hb.klMap hb.klMap_basis_sub_mem_low hlow (z := z₀) rfl
  rw [RingHom.id_apply] at htop
  have ha : DegLE (hb.basis.repr g z₀) n := htop ▸ hdeg z₀
  -- remove the term `g_{z₀} T_{z₀}`
  have hrepr' : hb.basis.repr (g - hb.basis.repr g z₀ • hb.basis z₀) =
      (hb.basis.repr g).erase z₀ := by
    rw [Finsupp.erase_eq_sub_single, map_sub, map_smul, hb.basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  have hmem : z₀ ∈ (hb.basis.repr g).support := Finsupp.mem_support_iff.mpr hz₀
  have hcard : (hb.basis.repr (g - hb.basis.repr g z₀ • hb.basis z₀)).support.card < m := by
    rw [hrepr', Finsupp.support_erase, Finset.card_erase_of_mem hmem, hm]
    have hpos : 0 < m := by
      rw [← hm]
      exact Finset.card_pos.mpr ⟨z₀, hmem⟩
    omega
  have hdeg' : ∀ z', DegLE (hb.basis.repr
      (hb.klMap (g - hb.basis.repr g z₀ • hb.basis z₀)) z') n := by
    intro z'
    rw [map_sub, map_smul, hb.klMap_basis, map_sub, map_smul, Finsupp.sub_apply,
      Finsupp.smul_apply, smul_eq_mul]
    refine (hdeg z').sub ?_
    have h := ha.mul (hb.degCoeff_kl z₀ z')
    rwa [add_zero] at h
  have hres := ih _ hcard (g - hb.basis.repr g z₀ • hb.basis z₀) rfl hdeg' z
  have e : hb.basis.repr g z = hb.basis.repr (g - hb.basis.repr g z₀ • hb.basis z₀) z +
      (Finsupp.single z₀ (hb.basis.repr g z₀)) z := by
    rw [hrepr', Finsupp.erase_eq_sub_single, Finsupp.sub_apply, sub_add_cancel]
  rw [e]
  refine hres.add ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact ha
  · exact degLE_zero n

/-- If the coefficients of `X` in the standard basis have degree `≤ n`, then so do its
coefficients in the Kazhdan–Lusztig basis. -/
theorem degLE_klBasis_repr {n : ℤ} {X : H} (hX : hb.DegCoeff X n) (z : W) :
    DegLE (hb.klBasis.repr X z) n := by
  rw [hb.klBasis_repr]
  refine hb.degLE_repr_of_degLE_repr_klMap _ _ rfl (fun z' => ?_) z
  rw [← hb.klEquiv_apply, LinearEquiv.apply_symm_apply]
  exact hX z'

/-! ### Lemma 13.5 -/

/-- The structure constants `h_{x,y,z}` of the Kazhdan–Lusztig basis:
`c_x c_y = ∑_z h_{x,y,z} c_z`. -/
noncomputable def klStructConst (x y z : W) : ℤ[T;T⁻¹] :=
  hb.klBasis.repr (hb.kl x * hb.kl y) z

/-- If `c_x c_y = ∑_z l_z c_z`, then `l_z = h_{x,y,z}`. -/
theorem eq_klStructConst {x y : W} {l : W →₀ ℤ[T;T⁻¹]}
    (h : hb.kl x * hb.kl y = Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl l) (z : W) :
    l z = hb.klStructConst x y z := by
  unfold klStructConst
  rw [h, hb.klBasis_repr_linearCombination]

/-- **Lusztig, Lemma 13.5(b).** If `N` is a bound for `(W, S, L)`, then
`v^{-N} h_{x,y,z} ∈ ℤ[v⁻¹]` for all `x, y, z`. -/
theorem degLE_klStructConst {N : ℕ} (hN : hb.IsBound N) (x y z : W) :
    DegLE (hb.klStructConst x y z) N := by
  have h1 : hb.DegCoeff (hb.kl x * hb.kl y) N := by
    have h := DegCoeff.mul hN (hb.degCoeff_kl x) (hb.degCoeff_kl y)
    simpa using h
  exact hb.degLE_klBasis_repr h1 z

/-- Lemma 13.5(b) with exponents: if `v^n` occurs in `h_{x,y,z}`, then `n ≤ N`. -/
theorem le_of_coeff_klStructConst_ne_zero {N : ℕ} (hN : hb.IsBound N) {x y z : W} {n : ℤ}
    (h : (hb.klStructConst x y z).coeff n ≠ 0) : n ≤ N := by
  by_contra hlt
  exact h (hb.degLE_klStructConst hN x y z n (not_le.mp hlt))

/-- `h_{e,z,z} = 1`. -/
theorem klStructConst_one (z : W) : hb.klStructConst 1 z z = 1 := by
  unfold klStructConst
  rw [hb.kl_one, one_mul, ← hb.klBasis_apply, hb.klBasis.repr_self, Finsupp.single_eq_same]

/-! ### The **a**-function -/

/-- The exponents `n ≥ 0` such that `v^n` occurs in some `h_{x,y,z}`, for a fixed `z`. -/
def aSet (z : W) : Set ℕ :=
  {n | ∃ x y : W, (hb.klStructConst x y z).coeff (n : ℤ) ≠ 0}

/-- Lusztig's **a**-function (Lusztig, 13.6): `a(z)` is the greatest `n` such that `v^n` occurs
in some `h_{x,y,z}`, `x, y ∈ W`. (It is meaningful when `(W, S, L)` is bounded.) -/
noncomputable def aFun (z : W) : ℕ :=
  sSup (hb.aSet z)

theorem zero_mem_aSet (z : W) : 0 ∈ hb.aSet z :=
  ⟨1, z, by rw [hb.klStructConst_one, Nat.cast_zero, coeff_one_zero']; exact one_ne_zero⟩

theorem bddAbove_aSet {N : ℕ} (hN : hb.IsBound N) (z : W) : BddAbove (hb.aSet z) :=
  ⟨N, fun n ⟨_, _, h⟩ => by exact_mod_cast hb.le_of_coeff_klStructConst_ne_zero hN h⟩

/-- `a(z) ≤ N` for every bound `N`. -/
theorem aFun_le {N : ℕ} (hN : hb.IsBound N) (z : W) : hb.aFun z ≤ N :=
  csSup_le ⟨0, hb.zero_mem_aSet z⟩ fun n ⟨_, _, h⟩ => by
    exact_mod_cast hb.le_of_coeff_klStructConst_ne_zero hN h

/-- The degree `a(z)` is attained: `v^{a(z)}` occurs in some `h_{x,y,z}`. -/
theorem exists_coeff_aFun_ne_zero {N : ℕ} (hN : hb.IsBound N) (z : W) :
    ∃ x y : W, (hb.klStructConst x y z).coeff (hb.aFun z : ℤ) ≠ 0 :=
  Nat.sSup_mem ⟨0, hb.zero_mem_aSet z⟩ (hb.bddAbove_aSet hN z)

/-- If `v^n` occurs in `h_{x,y,z}`, then `n ≤ a(z)`. -/
theorem le_aFun {N : ℕ} (hN : hb.IsBound N) {x y z : W} {n : ℤ}
    (h : (hb.klStructConst x y z).coeff n ≠ 0) : n ≤ hb.aFun z := by
  rcases lt_or_ge n 0 with hneg | hnn
  · exact le_trans hneg.le (Int.natCast_nonneg _)
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
    exact_mod_cast le_csSup (hb.bddAbove_aSet hN z) ⟨x, y, h⟩

/-- **The a-function is bounded by `N_L(W)`** (finite rank): `a(z) ≤ N_L(W)` for all `z ∈ W`.
For `L = ℓ` this answers Xi's question; in general it is Lusztig's Conjecture 13.4 in the form
used for the a-function. -/
theorem aFun_le_nL [Finite B] (z : W) : hb.aFun z ≤ nL cs L :=
  hb.aFun_le hb.isBound_nL z

/-! ### The converse of Lemma 13.5 -/

/-- The coordinates of `T_w` in the Kazhdan–Lusztig basis lie in `𝒜_{≤0}`. -/
theorem degLE_klBasis_repr_basis (w z : W) : DegLE (hb.klBasis.repr (hb.basis w) z) 0 :=
  hb.degLE_klBasis_repr (degCoeff_basis (hb := hb) w) z

/-- The coordinates of a product in the Kazhdan–Lusztig basis. -/
theorem klBasis_repr_mul (X Y : H) (z : W) :
    hb.klBasis.repr (X * Y) z =
      ∑ x ∈ (hb.klBasis.repr X).support, ∑ y ∈ (hb.klBasis.repr Y).support,
        hb.klBasis.repr X x * hb.klBasis.repr Y y * hb.klStructConst x y z := by
  conv_lhs => rw [← hb.klBasis.linearCombination_repr X, ← hb.klBasis.linearCombination_repr Y]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, klStructConst, hb.klBasis_apply]
  exact Finset.sum_comm

/-- If the coordinates of `X` in the Kazhdan–Lusztig basis have degree `≤ n`, then so do its
coefficients in the standard basis. -/
theorem degCoeff_of_degLE_klBasis_repr {n : ℤ} {X : H}
    (hX : ∀ z, DegLE (hb.klBasis.repr X z) n) : hb.DegCoeff X n := by
  intro w
  have e : X = ∑ z ∈ (hb.klBasis.repr X).support, hb.klBasis.repr X z • hb.kl z := by
    conv_lhs =>
      rw [← hb.linearCombination_kl_repr X, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [e, map_sum, Finsupp.finsetSum_apply]
  refine DegLE.sum fun z _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h := (hX z).mul (hb.degCoeff_kl z w)
  rwa [add_zero] at h

/-- **The converse of Lemma 13.5.** If `v^{-N} h_{x,y,z} ∈ ℤ[v⁻¹]` for all `x, y, z`, then `N`
is a bound for `(W, S, L)`. -/
theorem isBound_of_degLE_klStructConst {N : ℕ}
    (h : ∀ x y z, DegLE (hb.klStructConst x y z) N) : hb.IsBound N := by
  rw [hb.isBound_iff_degLE]
  intro x y z
  have hkl : ∀ z', DegLE (hb.klBasis.repr (hb.basis x * hb.basis y) z') N := by
    intro z'
    rw [hb.klBasis_repr_mul]
    refine DegLE.sum fun a _ => DegLE.sum fun b _ => ?_
    have h1 := ((hb.degLE_klBasis_repr_basis x a).mul (hb.degLE_klBasis_repr_basis y b)).mul
      (h a b z')
    simpa using h1
  exact hb.degCoeff_of_degLE_klBasis_repr hkl z

/-- `N` is a bound for `(W, S, L)` iff all `h_{x,y,z}` have degree `≤ N`. -/
theorem isBound_iff_degLE_klStructConst (N : ℕ) :
    hb.IsBound N ↔ ∀ x y z, DegLE (hb.klStructConst x y z) N :=
  ⟨fun h x y z => hb.degLE_klStructConst h x y z, hb.isBound_of_degLE_klStructConst⟩

/-- **The a-function attains `N_L(W)`** (finite rank): `a(z) = N_L(W)` for some `z ∈ W`. So
`max_z a(z) = N_L(W)`. Otherwise `N_L(W) - 1` would bound all `h_{x,y,z}`, hence be a bound,
while `N_L(W)` is the least bound. -/
theorem exists_aFun_eq_nL [Finite B] : ∃ z : W, hb.aFun z = nL cs L := by
  by_contra hcon
  push Not at hcon
  have hlt : ∀ z, hb.aFun z < nL cs L := fun z => lt_of_le_of_ne (hb.aFun_le_nL z) (hcon z)
  have hpos : 0 < nL cs L := lt_of_le_of_lt (Nat.zero_le _) (hlt 1)
  have hb' : hb.IsBound (nL cs L - 1) := by
    refine hb.isBound_of_degLE_klStructConst fun x y z k hk => ?_
    by_contra hne
    have h1 := hb.le_aFun hb.isBound_nL hne
    have h2 := hlt z
    have h3 : ((nL cs L - 1 : ℕ) : ℤ) = (nL cs L : ℤ) - 1 := by
      rw [Nat.cast_sub hpos]
      simp
    rw [h3] at hk
    omega
  have h4 := hb.isLeast_nL.2 hb'
  omega

end HeckeBasis

end LusztigBound
