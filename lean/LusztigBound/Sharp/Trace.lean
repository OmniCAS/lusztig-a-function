/-
The Hecke algebra in the standard basis: left multiplication, the coefficient formulas for
multiplication by `T_s`, the trace `τ`, the symmetries of the structure constants, and their
positivity (§2 of Q. Tang, *Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210).

For `X ∈ H` we write `[T_z] X` for `hb.basis.repr X z`, and `τ(X) = [T_e] X`.
-/
import LusztigBound.Sharp.Positive
import LusztigBound.Bounds.Bounds

namespace LusztigBound

open scoped LaurentPolynomial

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-! ### The unit and left multiplication -/

/-- `T_e = 1`. -/
theorem basis_one : hb.basis 1 = 1 := by
  have hlin : LinearMap.mulLeft ℤ[T;T⁻¹] (hb.basis 1) = LinearMap.id := by
    refine hb.basis.ext fun w => ?_
    rw [LinearMap.mulLeft_apply, LinearMap.id_apply, hb.basis_mul_basis 1 w (by simp), one_mul]
  have h := LinearMap.congr_fun hlin 1
  rwa [LinearMap.mulLeft_apply, LinearMap.id_apply, mul_one] at h

/-- `T_s T_w = T_{sw}` if `sw > w`. -/
theorem simple_mul_basis_of_not_isLeftDescent {w : W} {i : B} (hd : ¬cs.IsLeftDescent w i) :
    hb.basis (cs.simple i) * hb.basis w = hb.basis (cs.simple i * w) := by
  refine hb.basis_mul_basis _ _ ?_
  rw [cs.length_simple, cs.not_isLeftDescent_iff.mp hd]
  ring

/-- `T_s T_w = T_{sw} + ξ_s T_w` if `sw < w`. -/
theorem simple_mul_basis_of_isLeftDescent {w : W} {i : B} (hd : cs.IsLeftDescent w i) :
    hb.basis (cs.simple i) * hb.basis w = hb.basis (cs.simple i * w) + L.xi i • hb.basis w := by
  have hlen : cs.length (cs.simple i * (cs.simple i * w)) =
      cs.length (cs.simple i) + cs.length (cs.simple i * w) := by
    have := cs.isLeftDescent_iff.mp hd
    rw [← mul_assoc, cs.simple_mul_simple_self, one_mul, cs.length_simple]
    omega
  have hw : hb.basis w = hb.basis (cs.simple i) * hb.basis (cs.simple i * w) := by
    rw [hb.basis_mul_basis _ _ hlen, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  calc hb.basis (cs.simple i) * hb.basis w
      = (hb.basis (cs.simple i) * hb.basis (cs.simple i)) * hb.basis (cs.simple i * w) := by
        rw [mul_assoc, ← hw]
    _ = (L.xi i • hb.basis (cs.simple i) + hb.basis 1) * hb.basis (cs.simple i * w) := by
        rw [hb.basis_simple_sq]
    _ = L.xi i • (hb.basis (cs.simple i) * hb.basis (cs.simple i * w)) +
          hb.basis 1 * hb.basis (cs.simple i * w) := by
        rw [add_mul, smul_mul_assoc]
    _ = hb.basis (cs.simple i * w) + L.xi i • hb.basis w := by
        rw [← hw, hb.basis_one, one_mul, add_comm]

open Classical in
/-- `T_s T_w` in both cases. -/
theorem simple_mul_basis (w : W) (i : B) :
    hb.basis (cs.simple i) * hb.basis w =
      hb.basis (cs.simple i * w) + if cs.IsLeftDescent w i then L.xi i • hb.basis w else 0 := by
  split_ifs with hd
  · exact hb.simple_mul_basis_of_isLeftDescent hd
  · rw [add_zero]
    exact hb.simple_mul_basis_of_not_isLeftDescent hd

open Classical in
/-- `T_w T_s` in both cases. -/
theorem basis_mul_simple (w : W) (i : B) :
    hb.basis w * hb.basis (cs.simple i) =
      hb.basis (w * cs.simple i) + if cs.IsRightDescent w i then L.xi i • hb.basis w else 0 := by
  split_ifs with hd
  · exact hb.basis_mul_simple_of_isRightDescent hd
  · rw [add_zero]
    exact hb.basis_mul_simple_of_not_isRightDescent hd

/-! ### Coefficients of `T_s X` and `X T_s` -/

open Classical in
/-- `[T_w](T_s X) = [T_{sw}] X + ξ_s [T_w] X` if `sw < w`, and `[T_{sw}] X` otherwise. -/
theorem repr_simple_mul (X : H) (i : B) (w : W) :
    hb.basis.repr (hb.basis (cs.simple i) * X) w =
      hb.basis.repr X (cs.simple i * w) +
        if cs.IsLeftDescent w i then L.xi i * hb.basis.repr X w else 0 := by
  have key : (hb.basis.coord w).comp (LinearMap.mulLeft ℤ[T;T⁻¹] (hb.basis (cs.simple i))) =
      hb.basis.coord (cs.simple i * w) +
        (if cs.IsLeftDescent w i then L.xi i else 0) • hb.basis.coord w := by
    refine hb.basis.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.Basis.coord_apply, hb.simple_mul_basis z i, map_add,
      hb.basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    have e1 : (cs.simple i * z = w) = (z = cs.simple i * w) := by
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · rw [← h, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
      · rw [h, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    by_cases hzw : z = w
    · subst hzw
      by_cases hd : cs.IsLeftDescent z i
      · simp [hd, e1]
      · simp [hd, e1]
    · by_cases hd : cs.IsLeftDescent z i
      · simp [hd, e1, hzw]
      · simp [hd, e1, hzw]
  have h := LinearMap.congr_fun key X
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul] at h
  rw [h]
  split_ifs <;> simp

open Classical in
/-- `[T_w](X T_s) = [T_{ws}] X + ξ_s [T_w] X` if `ws < w`, and `[T_{ws}] X` otherwise. -/
theorem repr_mul_simple (X : H) (i : B) (w : W) :
    hb.basis.repr (X * hb.basis (cs.simple i)) w =
      hb.basis.repr X (w * cs.simple i) +
        if cs.IsRightDescent w i then L.xi i * hb.basis.repr X w else 0 := by
  have key : (hb.basis.coord w).comp (LinearMap.mulRight ℤ[T;T⁻¹] (hb.basis (cs.simple i))) =
      hb.basis.coord (w * cs.simple i) +
        (if cs.IsRightDescent w i then L.xi i else 0) • hb.basis.coord w := by
    refine hb.basis.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.Basis.coord_apply, hb.basis_mul_simple z i, map_add,
      hb.basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    have e1 : (z * cs.simple i = w) = (z = w * cs.simple i) := by
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · rw [← h, mul_assoc, cs.simple_mul_simple_self, mul_one]
      · rw [h, mul_assoc, cs.simple_mul_simple_self, mul_one]
    by_cases hzw : z = w
    · subst hzw
      by_cases hd : cs.IsRightDescent z i
      · simp [hd, e1]
      · simp [hd, e1]
    · by_cases hd : cs.IsRightDescent z i
      · simp [hd, e1, hzw]
      · simp [hd, e1, hzw]
  have h := LinearMap.congr_fun key X
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul] at h
  rw [h]
  split_ifs <;> simp

/-! ### The trace -/

/-- `[T_x] Y = τ(T_{x⁻¹} Y)` (paper, (2.2)). -/
theorem repr_eq_tau : ∀ (n : ℕ) (x : W), cs.length x = n → ∀ Y : H,
    hb.basis.repr Y x = hb.basis.repr (hb.basis x⁻¹ * Y) 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx Y
  by_cases h1 : x = 1
  · subst h1
    rw [inv_one, hb.basis_one, one_mul]
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
  have hlt : cs.length (cs.simple i * x) < n := hx ▸ hi
  -- `x = s x'` with `x' = s x` shorter, and `T_{x⁻¹} = T_{x'⁻¹} T_s`
  have hx' : ¬cs.IsLeftDescent (cs.simple i * x) i := by
    rw [← cs.isLeftDescent_iff_not_isLeftDescent_mul]
    exact hi
  have hlen := cs.isLeftDescent_iff.mp hi
  have he : (cs.simple i * x)⁻¹ * cs.simple i = x⁻¹ := by
    rw [mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_self, mul_one]
  have hinv : hb.basis x⁻¹ = hb.basis (cs.simple i * x)⁻¹ * hb.basis (cs.simple i) := by
    rw [hb.basis_mul_basis, he]
    rw [he, cs.length_inv, cs.length_inv, cs.length_simple]
    omega
  rw [hinv, mul_assoc, ← ih _ hlt (cs.simple i * x) rfl, hb.repr_simple_mul, ite_eq_right hx',
    add_zero, ← mul_assoc, cs.simple_mul_simple_self, one_mul]

/-- `[T_x] Y = τ(T_{x⁻¹} Y)`. -/
theorem repr_eq_tau' (x : W) (Y : H) :
    hb.basis.repr Y x = hb.basis.repr (hb.basis x⁻¹ * Y) 1 :=
  hb.repr_eq_tau _ x rfl Y

open Classical in
/-- `τ(T_x T_y) = δ_{x⁻¹, y}`. -/
theorem tau_basis_mul_basis (x y : W) :
    hb.basis.repr (hb.basis x * hb.basis y) 1 = if x⁻¹ = y then 1 else 0 := by
  have h := hb.repr_eq_tau' x⁻¹ (hb.basis y)
  rw [inv_inv] at h
  rw [← h, hb.basis.repr_self, Finsupp.single_apply]
  by_cases hxy : x⁻¹ = y
  · rw [ite_eq_left hxy, ite_eq_left hxy.symm]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]

/-- The trace is symmetric: `τ(XY) = τ(YX)` (paper, (2.2)). -/
theorem tau_mul_comm (X Y : H) :
    hb.basis.repr (X * Y) 1 = hb.basis.repr (Y * X) 1 := by
  classical
  have key : (LinearMap.mul ℤ[T;T⁻¹] H).compr₂ (hb.basis.coord 1) =
      ((LinearMap.mul ℤ[T;T⁻¹] H).compr₂ (hb.basis.coord 1)).flip := by
    refine hb.basis.ext fun x => hb.basis.ext fun y => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
      Module.Basis.coord_apply, hb.tau_basis_mul_basis]
    by_cases hxy : x⁻¹ = y
    · rw [ite_eq_left hxy, ite_eq_left (by rw [← hxy, inv_inv])]
    · rw [ite_eq_right hxy, ite_eq_right (fun h => hxy (by rw [← h, inv_inv]))]
  have h := LinearMap.congr_fun (LinearMap.congr_fun key X) Y
  simpa only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
    Module.Basis.coord_apply] using h

/-! ### Symmetries of the structure constants -/

/-- `f_{x,y,z} = f_{y,z⁻¹,x⁻¹}` (cyclic symmetry, from the symmetry of the trace). -/
theorem structConst_cyclic (x y z : W) :
    hb.structConst x y z = hb.structConst y z⁻¹ x⁻¹ := by
  unfold HeckeBasis.structConst
  rw [hb.repr_eq_tau' z, hb.tau_mul_comm, mul_assoc, hb.repr_eq_tau' x⁻¹, inv_inv]

/-- `f_{x,y,z} = f_{x⁻¹,z,y}` (paper, (2.3)). -/
theorem structConst_symm : ∀ (n : ℕ) (x : W), cs.length x = n → ∀ y z : W,
    hb.structConst x y z = hb.structConst x⁻¹ z y := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx y z
  unfold HeckeBasis.structConst
  by_cases h1 : x = 1
  · subst h1
    rw [inv_one, hb.basis_one, one_mul, one_mul, hb.basis.repr_self, hb.basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hyz : y = z
    · rw [ite_eq_left hyz, ite_eq_left hyz.symm]
    · rw [ite_eq_right hyz, ite_eq_right (Ne.symm hyz)]
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
  have hlt : cs.length (cs.simple i * x) < n := hx ▸ hi
  have hlen := cs.isLeftDescent_iff.mp hi
  -- `T_x = T_s T_{x'}` and `T_{x⁻¹} = T_{x'⁻¹} T_s`, where `x' = s x`
  have hT : hb.basis x = hb.basis (cs.simple i) * hb.basis (cs.simple i * x) := by
    rw [hb.basis_mul_basis]
    · rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]
    · rw [← mul_assoc, cs.simple_mul_simple_self, one_mul, cs.length_simple]
      omega
  have he : (cs.simple i * x)⁻¹ * cs.simple i = x⁻¹ := by
    rw [mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_self, mul_one]
  have hinv : hb.basis x⁻¹ = hb.basis (cs.simple i * x)⁻¹ * hb.basis (cs.simple i) := by
    rw [hb.basis_mul_basis, he]
    rw [he, cs.length_inv, cs.length_inv, cs.length_simple]
    omega
  have ih' := fun y z => ih _ hlt (cs.simple i * x) rfl y z
  unfold HeckeBasis.structConst at ih'
  rw [hT, mul_assoc, hb.repr_simple_mul, ih', hinv, mul_assoc, hb.simple_mul_basis z i,
    mul_add, map_add, Finsupp.add_apply]
  congr 1
  split_ifs with hd
  · rw [ih', mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · rw [mul_zero, map_zero, Finsupp.zero_apply]

/-- `f_{x,y,z} = f_{x⁻¹,z,y}`. -/
theorem structConst_symm' (x y z : W) : hb.structConst x y z = hb.structConst x⁻¹ z y :=
  hb.structConst_symm _ x rfl y z

/-! ### Positivity -/

/-- `ξ_I` has a positive leading coefficient. -/
theorem _root_.LusztigBound.WeightFunction.posLead_xiProd (L : WeightFunction cs) (ω : List B)
    (I : Finset ℕ) : PosLead (L.xiProd ω I) := by
  unfold WeightFunction.xiProd
  refine PosLead.prod fun i _ => ?_
  cases ω[i]? with
  | none => exact posLead_one
  | some s => exact L.posLead_xi s

/-- The structure constants `f_{x,y,z}` are zero or have a positive leading coefficient: they
are sums of the `ξ_I` (paper, §2: "positive fold polynomials"). -/
theorem posLead_structConst (x y z : W) : PosLead (hb.structConst x y z) := by
  classical
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced y
  rw [HeckeBasis.structConst, hb.repr_basis_mul_basis_wordProd x z ω hω]
  refine PosLead.sum fun I _ => ?_
  split_ifs
  · exact L.posLead_xiProd ω I
  · exact posLead_zero

/-- `N` is a bound iff all structure constants have degree `≤ N`. -/
theorem isBound_iff_degLE (N : ℕ) :
    hb.IsBound N ↔ ∀ x y z : W, DegLE (hb.structConst x y z) N := by
  constructor
  · intro h x y z k hk
    by_contra hne
    have := h x y z k hne
    omega
  · intro h x y z n hn
    by_contra hlt
    exact hn (h x y z n (by omega))

/-- The coordinates of a product in terms of the structure constants. -/
theorem repr_mul (X Y : H) (z : W) :
    hb.basis.repr (X * Y) z =
      ∑ x ∈ (hb.basis.repr X).support, ∑ y ∈ (hb.basis.repr Y).support,
        hb.basis.repr X x * hb.basis.repr Y y * hb.structConst x y z := by
  conv_lhs => rw [← hb.basis.linearCombination_repr X, ← hb.basis.linearCombination_repr Y]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, HeckeBasis.structConst]
  exact Finset.sum_comm

/-- All coordinates of `X` in the standard basis are zero or have a positive leading
coefficient. -/
def PosCoeff (X : H) : Prop :=
  ∀ z, PosLead (hb.basis.repr X z)

/-- All coordinates of `X` in the standard basis have degree `≤ n`. -/
def DegCoeff (X : H) (n : ℤ) : Prop :=
  ∀ z, DegLE (hb.basis.repr X z) n

theorem posCoeff_zero : hb.PosCoeff 0 := fun z => by
  rw [map_zero, Finsupp.zero_apply]
  exact posLead_zero

theorem posCoeff_basis (x : W) : hb.PosCoeff (hb.basis x) := fun z => by
  classical
  rw [hb.basis.repr_self, Finsupp.single_apply]
  split_ifs
  · exact posLead_one
  · exact posLead_zero

theorem posCoeff_one : hb.PosCoeff 1 := by
  rw [← hb.basis_one]
  exact hb.posCoeff_basis 1

variable {hb}

theorem PosCoeff.add {X Y : H} (hX : hb.PosCoeff X) (hY : hb.PosCoeff Y) :
    hb.PosCoeff (X + Y) := fun z => by
  rw [map_add, Finsupp.add_apply]
  exact (hX z).add (hY z)

theorem PosCoeff.smul {X : H} {a : ℤ[T;T⁻¹]} (ha : PosLead a) (hX : hb.PosCoeff X) :
    hb.PosCoeff (a • X) := fun z => by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact ha.mul (hX z)

theorem PosCoeff.sum {ι : Type*} {s : Finset ι} {f : ι → H} (h : ∀ i ∈ s, hb.PosCoeff (f i)) :
    hb.PosCoeff (∑ i ∈ s, f i) := fun z => by
  rw [map_sum, Finsupp.finsetSum_apply]
  exact PosLead.sum fun i hi => h i hi z

theorem PosCoeff.mul {X Y : H} (hX : hb.PosCoeff X) (hY : hb.PosCoeff Y) :
    hb.PosCoeff (X * Y) := fun z => by
  rw [hb.repr_mul]
  exact PosLead.sum fun x _ => PosLead.sum fun y _ =>
    ((hX x).mul (hY y)).mul (hb.posLead_structConst x y z)

theorem PosCoeff.pow {X : H} (hX : hb.PosCoeff X) (n : ℕ) : hb.PosCoeff (X ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact hb.posCoeff_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hX

theorem degCoeff_basis (x : W) : hb.DegCoeff (hb.basis x) 0 := fun z => by
  classical
  rw [hb.basis.repr_self, Finsupp.single_apply]
  split_ifs
  · exact degLE_one
  · exact degLE_zero 0

/-- If `D` is a bound, the degrees of the coordinates of a product add up to at most
`deg X + deg Y + D`. -/
theorem DegCoeff.mul {D : ℕ} (hD : hb.IsBound D) {X Y : H} {m n : ℤ} (hX : hb.DegCoeff X m)
    (hY : hb.DegCoeff Y n) : hb.DegCoeff (X * Y) (m + n + D) := fun z => by
  rw [hb.repr_mul]
  exact DegLE.sum fun x _ => DegLE.sum fun y _ =>
    ((hX x).mul (hY y)).mul ((hb.isBound_iff_degLE D).mp hD x y z)

/-- A product of `m ≥ 1` standard basis elements `T_a` has all coordinates of degree
`≤ (m - 1) D` (paper, proof of Theorem 1.1). -/
theorem degCoeff_basis_pow {D : ℕ} (hD : hb.IsBound D) (a : W) (m : ℕ) :
    hb.DegCoeff (hb.basis a ^ (m + 1)) (m * D) := by
  induction m with
  | zero =>
    rw [pow_one]
    simpa using hb.degCoeff_basis a
  | succ m ih =>
    rw [pow_succ]
    have h := ih.mul hD (hb.degCoeff_basis a)
    intro z
    refine (h z).mono ?_
    push_cast
    ring_nf
    exact le_refl _

end HeckeBasis

end LusztigBound
