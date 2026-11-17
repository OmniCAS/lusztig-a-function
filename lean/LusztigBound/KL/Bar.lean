/-
The bar involution of the Hecke algebra (G. Lusztig, *Hecke algebras with unequal parameters*,
§3.2 and §4).

* Every `T_w` is invertible in `H`; `T_s⁻¹ = T_s - ξ_s` with `ξ_s = v^{L(s)} - v^{-L(s)}`.
* There is a unique ring homomorphism `¯ : H → H` which is semilinear with respect to
  `¯ : 𝒜 → 𝒜` (`v ↦ v⁻¹`) and maps `T_s` to `T_s⁻¹` (`HeckeBasis.bar`, `isBar_bar`,
  `eq_bar_of_isBar`). It is an involution, and `T̄_w = T_{w⁻¹}⁻¹`.

The map is defined on the standard basis by `∑ a_w T_w ↦ ∑ ā_w T_{w⁻¹}⁻¹`; it is multiplicative
because `θ(T_s T_w) = θ(T_s) θ(T_w)` for all `s`, `w`.
-/
import LusztigBound.Defs.KL
import LusztigBound.Sharp.Trace

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-! ### The involution of `𝒜` -/

theorem coeff_barRing (p : ℤ[T;T⁻¹]) (n : ℤ) : (barRing p).coeff n = p.coeff (-n) :=
  LaurentPolynomial.invert_apply p n

theorem barRing_barRing (p : ℤ[T;T⁻¹]) : barRing (barRing p) = p :=
  LaurentPolynomial.involutive_invert p

theorem barRing_T (n : ℤ) :
    barRing (LaurentPolynomial.T n : ℤ[T;T⁻¹]) = LaurentPolynomial.T (-n) :=
  LaurentPolynomial.invert_T n

/-- `ξ̄_s = -ξ_s`. -/
theorem WeightFunction.barRing_xi (L : WeightFunction cs) (i : B) :
    barRing (L.xi i) = -L.xi i := by
  unfold WeightFunction.xi
  rw [map_sub, barRing_T, barRing_T, neg_neg, neg_sub]

/-- `¯ : 𝒜 → 𝒜` as a semilinear map. -/
noncomputable def barSemi : ℤ[T;T⁻¹] →ₛₗ[barRing] ℤ[T;T⁻¹] where
  toFun := barRing
  map_add' := map_add barRing
  map_smul' a p := by simp only [smul_eq_mul, map_mul]

theorem barSemi_apply (p : ℤ[T;T⁻¹]) : barSemi p = barRing p := rfl

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-- Induction on the standard basis: a property of the elements of `H` which holds for the
`T_w` and is preserved by sums and scalar multiples holds for all elements. -/
theorem basis_induction {p : H → Prop} (hbasis : ∀ w, p (hb.basis w)) (hzero : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (a : ℤ[T;T⁻¹]) x, p x → p (a • x))
    (h : H) : p h := by
  have hmem : h ∈ Submodule.span ℤ[T;T⁻¹] (Set.range hb.basis) := by
    rw [hb.basis.span_eq]
    exact Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact hbasis w
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul a x _ hx => exact hsmul a x hx

/-! ### Left descents -/

theorem not_isLeftDescent_simple_mul {x : W} {i : B} (hi : cs.IsLeftDescent x i) :
    ¬cs.IsLeftDescent (cs.simple i * x) i := by
  rw [cs.not_isLeftDescent_iff, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  exact (cs.isLeftDescent_iff.mp hi).symm

/-- If `s` is a left descent of `x`, then `T_x = T_s T_{sx}`. -/
theorem basis_eq_simple_mul {x : W} {i : B} (hi : cs.IsLeftDescent x i) :
    hb.basis x = hb.basis (cs.simple i) * hb.basis (cs.simple i * x) := by
  rw [hb.simple_mul_basis_of_not_isLeftDescent (not_isLeftDescent_simple_mul hi), ← mul_assoc,
    cs.simple_mul_simple_self, one_mul]

/-! ### Inverses of the `T_w` -/

/-- `T_s (T_s - ξ_s) = 1`. -/
theorem simple_mul_sub (i : B) :
    hb.basis (cs.simple i) * (hb.basis (cs.simple i) - L.xi i • (1 : H)) = 1 := by
  rw [mul_sub, hb.basis_simple_sq, mul_smul_comm, mul_one, hb.basis_one, add_sub_cancel_left]

/-- `(T_s - ξ_s) T_s = 1`. -/
theorem sub_mul_simple (i : B) :
    (hb.basis (cs.simple i) - L.xi i • (1 : H)) * hb.basis (cs.simple i) = 1 := by
  rw [sub_mul, hb.basis_simple_sq, smul_mul_assoc, one_mul, hb.basis_one, add_sub_cancel_left]

/-- `T_s` as a unit of `H`, with inverse `T_s - ξ_s`. -/
noncomputable def simpleUnit (i : B) : Hˣ where
  val := hb.basis (cs.simple i)
  inv := hb.basis (cs.simple i) - L.xi i • (1 : H)
  val_inv := hb.simple_mul_sub i
  inv_val := hb.sub_mul_simple i

/-- Every `T_w` is invertible in `H`. -/
theorem isUnit_basis (w : W) : IsUnit (hb.basis w) := by
  refine cs.simple_induction_left (p := fun w => IsUnit (hb.basis w)) w ?_ ?_
  · show IsUnit (hb.basis 1)
    rw [hb.basis_one]
    exact isUnit_one
  · intro w i ih
    by_cases hd : cs.IsLeftDescent w i
    · -- `T_s T_{sw} = T_w`
      have h := (hb.basis_eq_simple_mul hd).symm
      have e : hb.basis (cs.simple i * w) = ((hb.simpleUnit i)⁻¹ : Hˣ) * hb.basis w := by
        have hinv : (((hb.simpleUnit i)⁻¹ : Hˣ) : H) * hb.basis (cs.simple i) = 1 :=
          (hb.simpleUnit i).inv_mul
        rw [← h, ← mul_assoc, hinv, one_mul]
      rw [e]
      exact ((hb.simpleUnit i)⁻¹).isUnit.mul ih
    · rw [← hb.simple_mul_basis_of_not_isLeftDescent hd]
      exact (hb.simpleUnit i).isUnit.mul ih

/-- The inverse `T_w⁻¹` of `T_w` in `H`. -/
noncomputable def binv (w : W) : H :=
  ((hb.isUnit_basis w).unit⁻¹ : Hˣ)

theorem binv_mul (w : W) : hb.binv w * hb.basis w = 1 :=
  (hb.isUnit_basis w).val_inv_mul

theorem mul_binv (w : W) : hb.basis w * hb.binv w = 1 :=
  (hb.isUnit_basis w).mul_val_inv

/-- Inverses are unique: if `x T_w = 1`, then `x = T_w⁻¹`. -/
theorem eq_binv_of_mul_eq_one {w : W} {x : H} (h : x * hb.basis w = 1) : x = hb.binv w :=
  left_inv_eq_right_inv h (hb.mul_binv w)

theorem binv_one : hb.binv 1 = 1 := by
  have h : (1 : H) * hb.basis 1 = 1 := by rw [hb.basis_one, one_mul]
  exact (hb.eq_binv_of_mul_eq_one h).symm

/-- `T_s⁻¹ = T_s - ξ_s`. -/
theorem binv_simple (i : B) :
    hb.binv (cs.simple i) = hb.basis (cs.simple i) - L.xi i • (1 : H) :=
  (hb.eq_binv_of_mul_eq_one (hb.sub_mul_simple i)).symm

/-- `T_{xy}⁻¹ = T_y⁻¹ T_x⁻¹` when `ℓ(xy) = ℓ(x) + ℓ(y)`. -/
theorem binv_mul_of_length_add {x y : W}
    (h : cs.length (x * y) = cs.length x + cs.length y) :
    hb.binv (x * y) = hb.binv y * hb.binv x := by
  refine (hb.eq_binv_of_mul_eq_one ?_).symm
  rw [← hb.basis_mul_basis x y h, mul_assoc, ← mul_assoc (hb.binv x), hb.binv_mul, one_mul,
    hb.binv_mul]

/-! ### The bar involution -/

/-- The bar involution as a semilinear map: `∑ a_w T_w ↦ ∑ ā_w T_{w⁻¹}⁻¹`. -/
noncomputable def barₗ : H →ₛₗ[barRing] H :=
  ((Finsupp.linearCombination ℤ[T;T⁻¹] fun w => hb.binv w⁻¹).comp
    (Finsupp.mapRange.linearMap barSemi)).comp hb.basis.repr.toLinearMap

/-- `T̄_w = T_{w⁻¹}⁻¹`. -/
theorem barₗ_basis (w : W) : hb.barₗ (hb.basis w) = hb.binv w⁻¹ := by
  simp [barₗ, barSemi_apply]

theorem barₗ_smul (a : ℤ[T;T⁻¹]) (h : H) : hb.barₗ (a • h) = barRing a • hb.barₗ h :=
  hb.barₗ.map_smulₛₗ a h

theorem barₗ_one : hb.barₗ 1 = 1 := by
  rw [← hb.basis_one, hb.barₗ_basis, inv_one, hb.binv_one, hb.basis_one]

theorem barₗ_simple (i : B) :
    hb.barₗ (hb.basis (cs.simple i)) = hb.basis (cs.simple i) - L.xi i • (1 : H) := by
  rw [hb.barₗ_basis, cs.inv_simple, hb.binv_simple]

/-- `θ(T_s T_w) = θ(T_s) θ(T_w)`. -/
theorem barₗ_simple_mul_basis (i : B) (w : W) :
    hb.barₗ (hb.basis (cs.simple i) * hb.basis w) =
      hb.barₗ (hb.basis (cs.simple i)) * hb.barₗ (hb.basis w) := by
  have key : ∀ {w : W}, ¬cs.IsLeftDescent w i →
      hb.barₗ (hb.basis (cs.simple i) * hb.basis w) =
        hb.barₗ (hb.basis (cs.simple i)) * hb.barₗ (hb.basis w) := by
    intro w hd
    rw [hb.simple_mul_basis_of_not_isLeftDescent hd, hb.barₗ_basis, hb.barₗ_basis,
      hb.barₗ_basis, mul_inv_rev, cs.inv_simple]
    refine hb.binv_mul_of_length_add ?_
    have h1 := cs.not_isLeftDescent_iff.mp hd
    have h2 : w⁻¹ * cs.simple i = (cs.simple i * w)⁻¹ := by rw [mul_inv_rev, cs.inv_simple]
    rw [h2, cs.length_inv, cs.length_inv, cs.length_simple, h1]
  by_cases hd : cs.IsLeftDescent w i
  · -- `w = s w'` with `w' = s w`: `T_s T_w = T_{w'} + ξ_s T_w`
    have hbw : hb.barₗ (hb.basis w) =
        hb.barₗ (hb.basis (cs.simple i)) * hb.barₗ (hb.basis (cs.simple i * w)) := by
      conv_lhs => rw [hb.basis_eq_simple_mul hd]
      exact key (not_isLeftDescent_simple_mul hd)
    have hu : hb.barₗ (hb.basis (cs.simple i)) * hb.barₗ (hb.basis (cs.simple i)) =
        1 - L.xi i • hb.barₗ (hb.basis (cs.simple i)) := by
      rw [hb.barₗ_simple, sub_mul, hb.simple_mul_sub i, smul_mul_assoc, one_mul]
    rw [hb.simple_mul_basis_of_isLeftDescent hd, map_add, hb.barₗ_smul, L.barRing_xi, hbw,
      ← mul_assoc, hu, sub_mul, one_mul, smul_mul_assoc, neg_smul]
    abel
  · exact key hd

/-- `θ(T_s h) = θ(T_s) θ(h)`. -/
theorem barₗ_simple_mul (i : B) (h : H) :
    hb.barₗ (hb.basis (cs.simple i) * h) = hb.barₗ (hb.basis (cs.simple i)) * hb.barₗ h := by
  refine hb.basis_induction (p := fun h => hb.barₗ (hb.basis (cs.simple i) * h) =
    hb.barₗ (hb.basis (cs.simple i)) * hb.barₗ h) (hb.barₗ_simple_mul_basis i) ?_ ?_ ?_ h
  · simp
  · intro x y hx hy
    rw [mul_add, map_add, map_add, mul_add, hx, hy]
  · intro a x hx
    rw [mul_smul_comm, hb.barₗ_smul, hb.barₗ_smul, mul_smul_comm, hx]

/-- `θ(T_x h) = θ(T_x) θ(h)`, by induction on `ℓ(x)`. -/
theorem barₗ_basis_mul : ∀ (n : ℕ) (x : W), cs.length x = n → ∀ h : H,
    hb.barₗ (hb.basis x * h) = hb.barₗ (hb.basis x) * hb.barₗ h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx h
  by_cases h1 : x = 1
  · subst h1
    rw [hb.basis_one, one_mul, hb.barₗ_one, one_mul]
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
  have hlt : cs.length (cs.simple i * x) < n := by
    have := cs.isLeftDescent_iff.mp hi
    omega
  rw [hb.basis_eq_simple_mul hi, mul_assoc, hb.barₗ_simple_mul, ih _ hlt _ rfl,
    hb.barₗ_simple_mul, mul_assoc]

/-- The bar involution is multiplicative. -/
theorem barₗ_mul (h₁ h₂ : H) : hb.barₗ (h₁ * h₂) = hb.barₗ h₁ * hb.barₗ h₂ := by
  refine hb.basis_induction (p := fun h₁ => hb.barₗ (h₁ * h₂) = hb.barₗ h₁ * hb.barₗ h₂)
    (fun x => hb.barₗ_basis_mul _ x rfl h₂) ?_ ?_ ?_ h₁
  · simp
  · intro x y hx hy
    rw [add_mul, map_add, map_add, add_mul, hx, hy]
  · intro a x hx
    rw [smul_mul_assoc, hb.barₗ_smul, hb.barₗ_smul, smul_mul_assoc, hx]

/-- **The bar involution** `¯ : H → H` (Lusztig, 4.1). -/
noncomputable def bar : H →+* H where
  toFun := hb.barₗ
  map_one' := hb.barₗ_one
  map_mul' := hb.barₗ_mul
  map_zero' := map_zero _
  map_add' := map_add _

theorem bar_apply (h : H) : hb.bar h = hb.barₗ h := rfl

theorem bar_smul (a : ℤ[T;T⁻¹]) (h : H) : hb.bar (a • h) = barRing a • hb.bar h :=
  hb.barₗ_smul a h

/-- `T̄_w = T_{w⁻¹}⁻¹`. -/
theorem bar_basis (w : W) : hb.bar (hb.basis w) = hb.binv w⁻¹ :=
  hb.barₗ_basis w

/-- `¯` is a bar involution in the sense of `HeckeBasis.IsBar`. -/
theorem isBar_bar : hb.IsBar hb.bar :=
  ⟨hb.bar_smul, fun i => by rw [hb.bar_basis, cs.inv_simple, hb.binv_mul]⟩

/-- The bar involution maps `T_w⁻¹` to `T_{w⁻¹}`. -/
theorem bar_binv (w : W) : hb.bar (hb.binv w) = hb.basis w⁻¹ := by
  have h1 : hb.bar (hb.binv w) * hb.bar (hb.basis w) = 1 := by
    rw [← map_mul, hb.binv_mul, map_one]
  have h2 : hb.bar (hb.basis w) * hb.basis w⁻¹ = 1 := by
    rw [hb.bar_basis, hb.binv_mul]
  exact left_inv_eq_right_inv h1 h2

/-- The bar involution is an involution. -/
theorem bar_bar (h : H) : hb.bar (hb.bar h) = h := by
  refine hb.basis_induction (p := fun h => hb.bar (hb.bar h) = h) ?_ ?_ ?_ ?_ h
  · intro w
    rw [hb.bar_basis, hb.bar_binv, inv_inv]
  · simp
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro a x hx
    rw [hb.bar_smul, hb.bar_smul, barRing_barRing, hx]

/-- **Uniqueness of the bar involution**: a ring homomorphism `θ : H → H` which is semilinear
with respect to `¯ : 𝒜 → 𝒜` and maps `T_s` to `T_s⁻¹` is the bar involution. -/
theorem eq_bar_of_isBar {θ : H →+* H} (hθ : hb.IsBar θ) : θ = hb.bar := by
  have hs : ∀ i, θ (hb.basis (cs.simple i)) = hb.bar (hb.basis (cs.simple i)) := fun i => by
    rw [hb.bar_basis, cs.inv_simple]
    exact hb.eq_binv_of_mul_eq_one (hθ.2 i)
  have hbasis : ∀ (n : ℕ) (x : W), cs.length x = n → θ (hb.basis x) = hb.bar (hb.basis x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x hx
    by_cases h1 : x = 1
    · subst h1
      rw [hb.basis_one, map_one, map_one]
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h1
    have hlt : cs.length (cs.simple i * x) < n := by
      have := cs.isLeftDescent_iff.mp hi
      omega
    have e := hb.basis_eq_simple_mul hi
    have e1 : θ (hb.basis x) =
        θ (hb.basis (cs.simple i)) * θ (hb.basis (cs.simple i * x)) := by
      conv_lhs => rw [e]
      exact map_mul θ _ _
    have e2 : hb.bar (hb.basis x) =
        hb.bar (hb.basis (cs.simple i)) * hb.bar (hb.basis (cs.simple i * x)) := by
      conv_lhs => rw [e]
      exact map_mul hb.bar _ _
    rw [e1, e2, hs, ih _ hlt _ rfl]
  refine RingHom.ext fun h => ?_
  refine hb.basis_induction (p := fun h => θ h = hb.bar h) (fun x => hbasis _ x rfl) ?_ ?_ ?_ h
  · simp
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro a x hx
    rw [hθ.1, hb.bar_smul, hx]

end HeckeBasis

end LusztigBound
