/-
Finite Coxeter groups and their Hecke algebras by tables: correctness.

For tables `tb : Tables B n` (`LusztigBound/Compute/Tables.lean`) and a Coxeter system `cs`,
`tb.Realizes cs` says that `w ↦ tb.elt cs w`, the product of the word `tb.word w`, is injective
and compatible with the tables; it is then a bijection `Fin n → W` (`Realizes.bijective`). Only
`Realizes` is specific to a group; everything else here is generic in the tables. Then:

* `Realizes.length_elt`, `Realizes.isLeftDescent_iff`, `Realizes.elt_mul`: lengths, left
  descents and products in `W` are read off the tables.
* `Realizes.weightFunction`: a weight function from a table of values.
* `Realizes.ev_lT`: the list operation `tb.lT i` is left multiplication by `T_s` in every Hecke
  algebra of `(W, S, L)`, when `L(s_i) = tb.wt i`.
* `Realizes.kl_eq`: if `tb.KLOK E μ` (a finite computation), the Kazhdan–Lusztig element `c_w` is
  the expression `E w` in the `c_s`, and `Realizes.kl_mul_kl` gives `c_s c_w` by the table `μ`.
* `Realizes.coeff_h`: the coefficient of `v^m` in `h_{x,y,z}` is `coeffAt (prodC E μ x y) z m`,
  an integer which the kernel computes.
* `Realizes.a_eq`: the value of the **a**-function from these coefficients.
-/
import LusztigBound.Compute.Tables
import LusztigBound.KL.Cells
import LusztigBound.KL.Ideals
import LusztigBound.Sharp.Trace

open scoped LaurentPolynomial

namespace LusztigBound

namespace Compute

open LaurentPolynomial

/-! ### Monomials and the interpretation of lists -/

/-- The monomial `c v^k`. -/
noncomputable def mon (k c : ℤ) : ℤ[T;T⁻¹] :=
  C c * T k

theorem mon_add_right (k c c' : ℤ) : mon k (c + c') = mon k c + mon k c' := by
  simp [mon, add_mul]

theorem mon_zero_right (k : ℤ) : mon k 0 = 0 := by
  simp [mon]

theorem mon_zero_one : mon 0 1 = 1 := by
  simp [mon]

theorem mon_mul_mon (k c k' c' : ℤ) : mon k c * mon k' c' = mon (k + k') (c * c') := by
  simp only [mon, map_mul, T_add]
  ring

theorem coeff_mon (k c m : ℤ) : (mon k c).coeff m = if k = m then c else 0 := by
  rw [mon, mul_comm, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (m - k)]
  · rw [one_mul, C_apply]
    by_cases hk : k = m
    · simp [hk]
    · simp [sub_ne_zero.mpr (Ne.symm hk), hk]
  · intro m' _
    omega

variable {B : Type*} {W : Type*} {M : CoxeterMatrix B} {n : ℕ}

section Ev

variable {H : Type*} [AddCommGroup H] [Module ℤ[T;T⁻¹] H] (b : Fin n → H)

/-- The element `∑ c v^k b_w` of `H` given by a list of monomials. -/
noncomputable def ev (l : Vec n) : H :=
  (l.map fun t => mon t.1 t.2.2 • b t.2.1).sum

@[simp] theorem ev_nil : ev b [] = 0 := rfl

@[simp] theorem ev_cons (t : Term n) (l : Vec n) :
    ev b (t :: l) = mon t.1 t.2.2 • b t.2.1 + ev b l := by
  simp [ev]

@[simp] theorem ev_append (l l' : Vec n) : ev b (l ++ l') = ev b l + ev b l' := by
  simp [ev]

theorem ev_scale (k c : ℤ) (l : Vec n) : ev b (scale k c l) = mon k c • ev b l := by
  induction l with
  | nil => simp [scale]
  | cons t l ih =>
    obtain ⟨k', w, c'⟩ := t
    simp only [scale, ev_cons, ih, smul_add, smul_smul, mon_mul_mon]

/-- The scalar `c (v^d + v^{-d})` (`c` if `d = 0`). -/
noncomputable def symC (c : ℤ) (d : ℕ) : ℤ[T;T⁻¹] :=
  if d = 0 then C c else C c * (T d + T (-d))

theorem ev_scaleSym (c : ℤ) (d : ℕ) (l : Vec n) : ev b (scaleSym c d l) = symC c d • ev b l := by
  unfold scaleSym symC
  split_ifs
  · rw [ev_scale]
    simp [mon]
  · rw [ev_append, ev_scale, ev_scale, ← add_smul]
    simp only [mon, mul_add]

theorem ev_insNZ (t : Term n) (l : Vec n) : ev b (insNZ t l) = ev b [t] + ev b l := by
  induction l with
  | nil => simp [insNZ]
  | cons a l ih =>
    obtain ⟨k, w, c⟩ := t
    obtain ⟨k', w', c'⟩ := a
    simp only [insNZ]
    split_ifs with h1 h2 h3
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [ev_cons, ev_nil, add_zero]
      rw [← add_assoc, ← add_smul, ← mon_add_right, add_comm c c', h2, mon_zero_right,
        zero_smul, zero_add]
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [ev_cons, ev_nil, add_zero, mon_add_right, add_smul]
      abel
    · simp
    · simp only [ev_cons, ih, ev_nil, add_zero]
      abel

theorem ev_ins (t : Term n) (l : Vec n) : ev b (ins t l) = ev b [t] + ev b l := by
  unfold ins
  split_ifs with h
  · obtain ⟨k, w, c⟩ := t
    simp only at h
    simp [h, mon_zero_right]
  · exact ev_insNZ b t l

@[simp] theorem ev_canon (l : Vec n) : ev b (canon l) = ev b l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [canon, List.foldr_cons, ← canon, ev_ins, ih, ev_cons, ev_cons, ev_nil, add_zero]

theorem ev_flatMap (f : Term n → Vec n) (l : Vec n) :
    ev b (l.flatMap f) = (l.map fun t => ev b (f t)).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih]

/-- The coefficients of a list of monomials, as a finitely supported function on `W`. -/
noncomputable def toF (e : Fin n → W) (l : Vec n) : W →₀ ℤ[T;T⁻¹] :=
  (l.map fun t => Finsupp.single (e t.2.1) (mon t.1 t.2.2)).sum

theorem ev_eq_linearCombination (e : Fin n → W) (c : W → H) (l : Vec n) :
    ev (c ∘ e) l = Finsupp.linearCombination ℤ[T;T⁻¹] c (toF e l) := by
  induction l with
  | nil => simp [toF]
  | cons t l ih =>
    simp only [ev_cons, ih, toF, List.map_cons, List.sum_cons, map_add,
      Finsupp.linearCombination_single, Function.comp_apply]

theorem coeff_toF {e : Fin n → W} (he : Function.Injective e) (l : Vec n) (y : Fin n) (m : ℤ) :
    (toF e l (e y)).coeff m = coeffAt l y m := by
  induction l with
  | nil => simp [toF, coeffAt]
  | cons t l ih =>
    obtain ⟨k, w, c⟩ := t
    classical
    rw [toF, List.map_cons, List.sum_cons, Finsupp.add_apply, ← toF, coeffAt,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    simp only [Finsupp.single_apply, he.eq_iff]
    by_cases hw : w = y
    · subst hw
      simp [coeff_mon]
    · simp [hw]

theorem repr_ev (bs : Module.Basis W ℤ[T;T⁻¹] H) (e : Fin n → W) (l : Vec n) :
    bs.repr (ev (bs ∘ e) l) = toF e l := by
  induction l with
  | nil => simp [toF]
  | cons t l ih =>
    simp only [ev_cons, map_add, map_smul, ih, Function.comp_apply, bs.repr_self, toF,
      List.map_cons, List.sum_cons, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem exists_of_coeffAt_ne_zero {l : Vec n} {y : Fin n} {m : ℤ} (h : coeffAt l y m ≠ 0) :
    ∃ t ∈ l, t.2.1 = y ∧ t.1 = m := by
  induction l with
  | nil => simp [coeffAt] at h
  | cons t l ih =>
    obtain ⟨k, w, c⟩ := t
    rw [coeffAt] at h
    by_cases hw : w = y ∧ k = m
    · exact ⟨_, List.mem_cons_self, hw.1, hw.2⟩
    · simp only [hw, ↓reduceIte, zero_add] at h
      obtain ⟨t, ht, h1, h2⟩ := ih h
      exact ⟨t, List.mem_cons_of_mem _ ht, h1, h2⟩

end Ev

/-! ### Expressions -/

section Expr

variable {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-- The value of an expression, the `X_i` being `g i`. -/
noncomputable def evalExprH (g : B → H) (E : Expr B) : H :=
  (E.map fun t => symC t.1 t.2.1 • (t.2.2.map g).prod).sum

theorem ev_foldr {b : Fin n → H} {act : B → Vec n → Vec n} {g : B → H}
    (hact : ∀ i l, ev b (act i l) = g i * ev b l) (word : List B) (x : Vec n) :
    ev b (word.foldr act x) = (word.map g).prod * ev b x := by
  induction word with
  | nil => simp
  | cons i word ih => simp [hact, ih, mul_assoc]

theorem ev_evalExpr {b : Fin n → H} {act : B → Vec n → Vec n} {g : B → H}
    (hact : ∀ i l, ev b (act i l) = g i * ev b l) (E : Expr B) (x : Vec n) :
    ev b (evalExpr act E x) = evalExprH g E * ev b x := by
  induction E with
  | nil => simp [evalExpr, evalExprH]
  | cons t E ih =>
    obtain ⟨c, d, word⟩ := t
    simp only [evalExpr, ev_append, ev_scaleSym, ev_foldr hact, ih, evalExprH, List.map_cons,
      List.sum_cons, add_mul, smul_mul_assoc]

theorem barRing_symC (c : ℤ) (d : ℕ) : barRing (symC c d) = symC c d := by
  unfold symC barRing
  split_ifs
  · simp
  · simp [add_comm]

end Expr

variable [Group W]

/-- The value of an expression in the `c_s`. -/
noncomputable def klExpr {cs : CoxeterSystem M W} {L : WeightFunction cs} {H : Type*} [Ring H]
    [Algebra ℤ[T;T⁻¹] H] (hb : HeckeBasis cs L H) (E : Expr B) : H :=
  evalExprH (fun i => hb.kl (cs.simple i)) E

namespace Tables

variable (tb : Tables B n) (cs : CoxeterSystem M W)

/-- The element of `W` with the word `tb.word w`. -/
def elt (w : Fin n) : W :=
  cs.wordProd (tb.word w)

/-- The tables describe `W`: `w ↦ tb.elt cs w` is injective, `tb.one` is the identity, `tb.sm`
is left multiplication by the simple reflections, and the lengths are right (the last condition
is the finite check `tb.LenOK`, which only involves the tables). -/
structure Realizes : Prop where
  gens : ∀ i, i ∈ tb.gens
  word_one : tb.word tb.one = []
  sm : ∀ i w, tb.elt cs (tb.sm i w) = cs.simple i * tb.elt cs w
  injective : Function.Injective (tb.elt cs)
  len : tb.LenOK

end Tables

/-- The image of `tb.elt cs w` under a hom `φ : W →* G` is `Mt w`, if the word of `w = s w'`
starts with `s` and continues with the word of `w'`, and `Mt w = A_s Mt w'`. -/
theorem Tables.hom_elt (tb : Tables B n) (cs : CoxeterSystem M W) {G : Type*} [Monoid G]
    (φ : W →* G) (A : B → G) (hA : ∀ i, φ (cs.simple i) = A i) (Mt : Fin n → G)
    (hword_one : tb.word tb.one = []) (hword_nil : ∀ w, tb.word w = [] → w = tb.one)
    (hone : Mt tb.one = 1)
    (hword : ∀ w i rest, tb.word w = i :: rest →
      tb.word (tb.sm i w) = rest ∧ (tb.sm i w).val < w.val ∧ Mt w = A i * Mt (tb.sm i w))
    (w : Fin n) : φ (tb.elt cs w) = Mt w := by
  induction w using WellFoundedLT.induction with
  | _ w ih => ?_
  cases hw : tb.word w with
  | nil =>
    rw [hword_nil w hw, hone, Tables.elt, hword_one, cs.wordProd_nil, map_one]
  | cons i rest =>
    obtain ⟨h1, h2, h3⟩ := hword w i rest hw
    rw [h3, Tables.elt, hw, cs.wordProd_cons, map_mul, hA, ← h1, ← Tables.elt, ih _ h2]

/-- The tables describe `W`, given an injective hom `φ : W →* G`, a table `Mt` of the images of
the elements, and finite checks in `G` (see `Tables.hom_elt`): `Mt (s w) = A_s Mt w`, and `Mt`
is injective. -/
theorem Tables.realizes_of_hom (tb : Tables B n) (cs : CoxeterSystem M W) {G : Type*} [Monoid G]
    (φ : W →* G) (hφ : Function.Injective φ) (A : B → G) (hA : ∀ i, φ (cs.simple i) = A i)
    (Mt : Fin n → G) (hgens : ∀ i, i ∈ tb.gens) (hword_one : tb.word tb.one = [])
    (hword_nil : ∀ w, tb.word w = [] → w = tb.one) (hone : Mt tb.one = 1)
    (hword : ∀ w i rest, tb.word w = i :: rest →
      tb.word (tb.sm i w) = rest ∧ (tb.sm i w).val < w.val ∧ Mt w = A i * Mt (tb.sm i w))
    (hsm : ∀ i w, Mt (tb.sm i w) = A i * Mt w)
    (hinj : ∀ a b, Mt a = Mt b → a = b) (hlen : tb.LenOK) : tb.Realizes cs := by
  have hMt := tb.hom_elt cs φ A hA Mt hword_one hword_nil hone hword
  refine ⟨hgens, hword_one, fun i w => hφ ?_, fun a b hab => hinj a b ?_, hlen⟩
  · rw [hMt, map_mul, hA, hMt, hsm]
  · rw [← hMt, ← hMt, hab]

namespace Tables.Realizes

variable {tb : Tables B n} {cs : CoxeterSystem M W} (h : tb.Realizes cs)
include h

theorem elt_one : tb.elt cs tb.one = 1 := by
  simp [Tables.elt, h.word_one]

theorem surjective : Function.Surjective (tb.elt cs) := by
  intro w
  induction w using cs.simple_induction_left with
  | one => exact ⟨tb.one, h.elt_one⟩
  | mul_simple_left w i ih =>
    obtain ⟨x, rfl⟩ := ih
    exact ⟨tb.sm i x, h.sm i x⟩

theorem bijective : Function.Bijective (tb.elt cs) :=
  ⟨h.injective, h.surjective⟩

theorem sm_sm (i : B) (w : Fin n) : tb.sm i (tb.sm i w) = w :=
  h.injective (by rw [h.sm, h.sm, ← mul_assoc, cs.simple_mul_simple_self, one_mul])

theorem length_elt_le : ∀ k, ∀ w : Fin n, tb.len w = k → cs.length (tb.elt cs w) ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hw
    by_cases h1 : w = tb.one
    · subst h1
      rw [h.elt_one, cs.length_one]
      omega
    · obtain ⟨i, _, hlt⟩ := h.len.2.2 w h1
      have h2 := ih _ (hw ▸ hlt) (tb.sm i w) rfl
      rw [h.sm] at h2
      rcases cs.length_simple_mul (tb.elt cs w) i with h3 | h3 <;> omega

theorem le_length_elt : ∀ k, ∀ w : Fin n, cs.length (tb.elt cs w) = k → tb.len w ≤ k := by
  intro k
  induction k with
  | zero =>
    intro w hw
    rw [cs.length_eq_zero_iff, ← h.elt_one, h.injective.eq_iff] at hw
    subst hw
    rw [h.len.1]
  | succ k ih =>
    intro w hw
    have hne : tb.elt cs w ≠ 1 := by
      intro h1
      rw [h1, cs.length_one] at hw
      omega
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
    have hl := cs.isLeftDescent_iff.mp hi
    have h1 := ih (tb.sm i w) (by rw [h.sm]; omega)
    have h2 := h.len.2.1 i (h.gens i) (tb.sm i w)
    rw [h.sm_sm] at h2
    omega

theorem length_elt (w : Fin n) : cs.length (tb.elt cs w) = tb.len w :=
  le_antisymm (h.length_elt_le _ w rfl) (h.le_length_elt _ w rfl)

theorem isLeftDescent_iff (i : B) (w : Fin n) :
    cs.IsLeftDescent (tb.elt cs w) i ↔ tb.len (tb.sm i w) < tb.len w := by
  rw [CoxeterSystem.IsLeftDescent, ← h.sm, h.length_elt, h.length_elt]

theorem wordProd_mul_elt (ω : List B) (y : Fin n) :
    cs.wordProd ω * tb.elt cs y = tb.elt cs (ω.foldr tb.sm y) := by
  induction ω with
  | nil => simp
  | cons i ω ih => rw [cs.wordProd_cons, mul_assoc, ih, List.foldr_cons, h.sm]

theorem elt_mul (x y : Fin n) : tb.elt cs (tb.mul x y) = tb.elt cs x * tb.elt cs y :=
  (h.wordProd_mul_elt _ y).symm

theorem simple_eq (i : B) : cs.simple i = tb.elt cs (tb.sm i tb.one) := by
  rw [h.sm, h.elt_one, mul_one]

/-- The bijection `Fin n ≃ W`. -/
noncomputable def equiv : Fin n ≃ W :=
  Equiv.ofBijective _ h.bijective

theorem equiv_apply (w : Fin n) : h.equiv w = tb.elt cs w := rfl

/-- A weight function given by a table `wt` of its values, additive on length-additive products
and positive on the simple reflections. -/
noncomputable def weightFunction (wt : Fin n → ℕ)
    (hadd : ∀ x y : Fin n, tb.len (tb.mul x y) = tb.len x + tb.len y →
      wt (tb.mul x y) = wt x + wt y)
    (hpos : ∀ i ∈ tb.gens, 0 < wt (tb.sm i tb.one)) : WeightFunction cs where
  toFun w := wt (h.equiv.symm w)
  map_mul_of_length_add w w' hl := by
    obtain ⟨x, rfl⟩ := h.equiv.surjective w
    obtain ⟨y, rfl⟩ := h.equiv.surjective w'
    simp only [equiv_apply, ← h.elt_mul, h.length_elt] at hl ⊢
    rw [← equiv_apply h, ← equiv_apply h, ← equiv_apply h]
    simp only [Equiv.symm_apply_apply]
    exact hadd x y hl
  simple_pos i := by
    rw [h.simple_eq i, ← equiv_apply h, Equiv.symm_apply_apply]
    exact hpos i (h.gens i)

theorem weightFunction_simple (wt : Fin n → ℕ) (hadd) (hpos) (i : B) :
    h.weightFunction wt hadd hpos (cs.simple i) = wt (tb.sm i tb.one) := by
  change wt (h.equiv.symm _) = _
  rw [h.simple_eq i, ← equiv_apply h, Equiv.symm_apply_apply]

/-! ### The Hecke algebra -/

variable {L : WeightFunction cs} {H : Type*} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  (hb : HeckeBasis cs L H) (hL : ∀ i, L (cs.simple i) = tb.wt i)
include hL

omit h in
theorem mon_mul_xi (k c : ℤ) (i : B) :
    mon k c * L.xi i = mon (k + tb.wt i) c + mon (k - tb.wt i) (-c) := by
  rw [WeightFunction.xi, hL, mul_sub]
  simp only [mon, mul_assoc, ← T_add, map_neg, neg_mul, sub_eq_add_neg]

/-- `tb.lT i` is left multiplication by `T_{s_i}`. -/
theorem ev_lT (i : B) (l : Vec n) :
    ev (hb.basis ∘ tb.elt cs) (tb.lT i l) =
      hb.basis (cs.simple i) * ev (hb.basis ∘ tb.elt cs) l := by
  induction l with
  | nil => simp [Tables.lT]
  | cons t l ih =>
    obtain ⟨k, w, c⟩ := t
    simp only [Tables.lT]
    split_ifs with hd
    · have hd' := (h.isLeftDescent_iff i w).mpr hd
      simp only [ev_cons, ih, Function.comp_apply, mul_add, mul_smul_comm,
        hb.simple_mul_basis_of_isLeftDescent hd', h.sm, smul_add, smul_smul,
        mon_mul_xi hL, add_smul]
      abel
    · have hd' : ¬cs.IsLeftDescent (tb.elt cs w) i := fun h' => hd ((h.isLeftDescent_iff i w).mp h')
      simp only [ev_cons, ih, Function.comp_apply, mul_add, mul_smul_comm,
        hb.simple_mul_basis_of_not_isLeftDescent hd', h.sm]

/-- `tb.lCT i` is left multiplication by `c_{s_i}`. -/
theorem ev_lCT (i : B) (l : Vec n) :
    ev (hb.basis ∘ tb.elt cs) (tb.lCT i l) = hb.kl (cs.simple i) * ev (hb.basis ∘ tb.elt cs) l := by
  rw [Tables.lCT, ev_canon, ev_append, h.ev_lT hb hL, ev_scale, hb.kl_simple, add_mul,
    smul_mul_assoc, one_mul, hL]
  simp [mon]

omit h hL in
theorem bar_klExpr (E : Expr B) : hb.bar (klExpr hb E) = klExpr hb E := by
  unfold klExpr evalExprH
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, hb.bar_smul, barRing_symC, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  exact hb.bar_kl _

theorem ev_klVec (E : Expr B) :
    ev (hb.basis ∘ tb.elt cs) (tb.klVec E) = klExpr hb E := by
  rw [Tables.klVec, ev_canon, ev_evalExpr (h.ev_lCT hb hL), ev_cons, ev_nil, add_zero,
    Function.comp_apply, h.elt_one, hb.basis_one, mon_zero_one, one_smul, mul_one]
  rfl

omit hL in
theorem coeff_single_elt (y w : Fin n) (m : ℤ) :
    ((Finsupp.single (tb.elt cs w) (1 : ℤ[T;T⁻¹])) (tb.elt cs y)).coeff m =
      if y = w ∧ m = 0 then 1 else 0 := by
  classical
  simp only [Finsupp.single_apply, h.injective.eq_iff]
  by_cases hy : w = y
  · subst hy
    have := coeff_mon 0 1 m
    rw [mon_zero_one] at this
    rw [ite_eq_left rfl, this]
    by_cases hm : m = 0 <;> simp [hm, eq_comm]
  · simp [hy, Ne.symm hy]

omit hL in
/-- **Uniqueness**: a bar-invariant element with expansion `l`, where `l = T_w` modulo `H_{<0}`, is
the Kazhdan–Lusztig element `c_w`. -/
theorem eq_kl_of_isKLVec {w : Fin n} {l : Vec n} (hK : IsKLVec w l)
    (hbar : hb.bar (ev (hb.basis ∘ tb.elt cs) l) = ev (hb.basis ∘ tb.elt cs) l) :
    hb.kl (tb.elt cs w) = ev (hb.basis ∘ tb.elt cs) l := by
  have hδ := hb.eq_zero_of_bar_eq_of_isNegative
    (δ := ev (hb.basis ∘ tb.elt cs) l - hb.kl (tb.elt cs w))
    (by rw [map_sub, hbar, hb.bar_kl]) (fun z => by
      have e : ev (hb.basis ∘ tb.elt cs) l - hb.kl (tb.elt cs w) =
          (ev (hb.basis ∘ tb.elt cs) l - hb.basis (tb.elt cs w)) -
            (hb.kl (tb.elt cs w) - hb.basis (tb.elt cs w)) := by
        abel
      rw [e, map_sub, Finsupp.sub_apply]
      refine IsNegative.sub ?_ (hb.isNegative_repr_kl_sub _ z)
      obtain ⟨y, rfl⟩ := h.surjective z
      rw [map_sub, Finsupp.sub_apply, hb.basis.repr_self, repr_ev]
      intro m hm
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_toF h.injective,
        h.coeff_single_elt]
      by_cases hc : coeffAt l y m = 0
      · rw [hc]
        by_cases hyw : y = w ∧ m = 0
        · obtain ⟨rfl, rfl⟩ := hyw
          exact absurd hK.1 (by rw [hc]; decide)
        · simp only [hyw, ↓reduceIte, sub_zero]
      · obtain ⟨t, ht, rfl, rfl⟩ := exists_of_coeffAt_ne_zero hc
        rw [hK.2 t ht hm, sub_self])
  exact (sub_eq_zero.mp hδ).symm

/-- **The Kazhdan–Lusztig elements**: if `tb.KLOK E μ`, then `c_w` is the expression `E w`. -/
theorem kl_eq {E : Fin n → Expr B} {μ : B → Fin n → Vec n} (hok : tb.KLOK E μ) (w : Fin n) :
    hb.kl (tb.elt cs w) = klExpr hb (E w) := by
  rw [← h.ev_klVec hb hL]
  exact h.eq_kl_of_isKLVec hb (hok.1 w) (by rw [h.ev_klVec hb hL, bar_klExpr])

/-! ### Products: the coefficients of the `h_{x,y,z}` and the a-function -/

section Products

variable {Q : Fin n → Fin n → Vec n}
  (hQ : ∀ x y, ev (hb.kl ∘ tb.elt cs) (Q x y) = hb.kl (tb.elt cs x) * hb.kl (tb.elt cs y))
include hQ

omit h hL in
/-- The structure constants `h_{x,y,z}` of the Kazhdan–Lusztig datum, from a table `Q` of the
products `c_x c_y`. -/
theorem h_eq_of (D : KLData hb) (x y : Fin n) :
    D.h (tb.elt cs x) (tb.elt cs y) = toF (tb.elt cs) (Q x y) := by
  refine Finsupp.ext fun z => ?_
  rw [D.h_apply]
  refine (hb.eq_klStructConst ?_ z).symm
  rw [← ev_eq_linearCombination, hQ]

omit hL in
theorem coeff_h_of (D : KLData hb) (x y z : Fin n) (m : ℤ) :
    (D.h (tb.elt cs x) (tb.elt cs y) (tb.elt cs z)).coeff m = coeffAt (Q x y) z m := by
  rw [h_eq_of hb hQ D, coeff_toF h.injective]

omit hL in
/-- `h_{x,y,z} = 0` if no monomial `v^k c_z` occurs in `Q x y`. -/
theorem h_eq_zero_of (D : KLData hb) {x y z : Fin n} (hz : ∀ t ∈ Q x y, t.2.1 ≠ z) :
    D.h (tb.elt cs x) (tb.elt cs y) (tb.elt cs z) = 0 := by
  refine LaurentPolynomial.ext fun m => ?_
  rw [h.coeff_h_of hb hQ D]
  by_contra hc
  obtain ⟨t, ht, h1, -⟩ := exists_of_coeffAt_ne_zero hc
  exact hz t ht h1
  
omit hL in
/-- **The a-function**: if no monomial `v^k c_z` with `k > A(z)` occurs in any `c_x c_y`, and
`v^{A(z)} c_z` occurs in `c_{x₀} c_{y₀}`, then `a(z) = A(z)`. -/
theorem a_eq_of (D : KLData hb) {A : Fin n → ℕ}
    (hA : ∀ x y : Fin n, ∀ t ∈ Q x y, t.1 ≤ (A t.2.1 : ℤ))
    {z : Fin n} (x₀ y₀ : Fin n) (h₀ : coeffAt (Q x₀ y₀) z (A z) ≠ 0) :
    D.a (tb.elt cs z) = A z := by
  apply le_antisymm
  · obtain ⟨x, y, hxy⟩ := D.a_attained (tb.elt cs z)
    obtain ⟨x, rfl⟩ := h.surjective x
    obtain ⟨y, rfl⟩ := h.surjective y
    rw [h.coeff_h_of hb hQ D] at hxy
    obtain ⟨t, ht, rfl, ht'⟩ := exists_of_coeffAt_ne_zero hxy
    have := hA x y t ht
    omega
  · have := D.a_bound _ _ _ _ (by rw [h.coeff_h_of hb hQ D]; exact h₀)
    exact_mod_cast this

end Products

/-! ### The Kazhdan–Lusztig elements as expressions (used for `B₂`) -/

section Expr

variable {E : Fin n → Expr B} {μ : B → Fin n → Vec n} (hok : tb.KLOK E μ)
include hok

theorem ev_expandKL (m : Vec n) :
    ev (hb.basis ∘ tb.elt cs) (tb.expandKL E m) = ev (hb.kl ∘ tb.elt cs) m := by
  induction m with
  | nil => simp [Tables.expandKL]
  | cons t m ih =>
    simp only [Tables.expandKL, List.flatMap_cons, ev_append, ev_scale] at ih ⊢
    rw [ih, h.ev_klVec hb hL, ← h.kl_eq hb hL hok, ev_cons, Function.comp_apply]

/-- `c_s c_w = ∑ μ_{s,w}`, the sum being read in the Kazhdan–Lusztig basis. -/
theorem kl_mul_kl (i : B) (w : Fin n) :
    hb.kl (cs.simple i) * hb.kl (tb.elt cs w) = ev (hb.kl ∘ tb.elt cs) (μ i w) := by
  have h1 := congrArg (ev (hb.basis ∘ tb.elt cs)) (hok.2 i (h.gens i) w)
  rw [ev_canon, ev_canon, h.ev_lCT hb hL, h.ev_klVec hb hL, ← h.kl_eq hb hL hok,
    h.ev_expandKL hb hL hok] at h1
  exact h1

/-- `lC μ i` is left multiplication by `c_{s_i}` in the Kazhdan–Lusztig basis. -/
theorem ev_lC (i : B) (l : Vec n) :
    ev (hb.kl ∘ tb.elt cs) (lC μ i l) = hb.kl (cs.simple i) * ev (hb.kl ∘ tb.elt cs) l := by
  rw [lC, ev_canon, ev_flatMap]
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih, ev_scale, ← h.kl_mul_kl hb hL hok, ev_cons, mul_add,
      mul_smul_comm, Function.comp_apply]

/-- `prodC E μ x y` is `c_x c_y` in the Kazhdan–Lusztig basis. -/
theorem ev_prodC (x y : Fin n) :
    ev (hb.kl ∘ tb.elt cs) (prodC E μ x y) = hb.kl (tb.elt cs x) * hb.kl (tb.elt cs y) := by
  rw [prodC, ev_canon, ev_evalExpr (h.ev_lC hb hL hok), h.kl_eq hb hL hok x, ev_cons, ev_nil,
    add_zero, mon_zero_one, one_smul]
  rfl

theorem coeff_h (D : KLData hb) (x y z : Fin n) (m : ℤ) :
    (D.h (tb.elt cs x) (tb.elt cs y) (tb.elt cs z)).coeff m = coeffAt (prodC E μ x y) z m :=
  h.coeff_h_of hb (h.ev_prodC hb hL hok) D x y z m

theorem a_eq (D : KLData hb) {A : Fin n → ℕ}
    (hA : ∀ x y : Fin n, ∀ t ∈ prodC E μ x y, t.1 ≤ (A t.2.1 : ℤ))
    {z : Fin n} (x₀ y₀ : Fin n) (h₀ : coeffAt (prodC E μ x₀ y₀) z (A z) ≠ 0) :
    D.a (tb.elt cs z) = A z :=
  h.a_eq_of hb (h.ev_prodC hb hL hok) D hA x₀ y₀ h₀

end Expr

/-! ### The Kazhdan–Lusztig elements by recursion, products by a certificate (used for `B₃`) -/

omit h hL in
theorem ev_eq_of_coeffAt {b : Fin n → H} {l l' : Vec n}
    (hc : ∀ z k, coeffAt l z k = coeffAt l' z k) : ev b l = ev b l' := by
  have e1 := ev_eq_linearCombination (W := Fin n) id b l
  have e2 := ev_eq_linearCombination (W := Fin n) id b l'
  have hF : toF id l = toF id l' := by
    refine Finsupp.ext fun z => LaurentPolynomial.ext fun k => ?_
    have h1 := coeff_toF Function.injective_id l z k
    have h2 := coeff_toF Function.injective_id l' z k
    simp only [id] at h1 h2
    rw [h1, h2, hc]
  rw [Function.comp_id] at e1 e2
  rw [e1, e2, hF]

/-- `v ↦ v⁻¹` on a list of monomials. -/
def barVec (l : Vec n) : Vec n :=
  l.map fun t => (-t.1, t.2.1, t.2.2)

omit h hL in
theorem coeffAt_barVec (l : Vec n) (z : Fin n) (k : ℤ) :
    coeffAt (barVec l) z k = coeffAt l z (-k) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨k', w, c⟩ := t
    simp only [barVec, List.map_cons, coeffAt] at ih ⊢
    rw [ih]
    congr 1
    by_cases hw : w = z
    · subst hw
      split_ifs with h1 h2 h2
      · rfl
      · obtain ⟨-, h1⟩ := h1
        exact absurd ⟨rfl, by omega⟩ h2
      · obtain ⟨-, h2⟩ := h2
        exact absurd ⟨rfl, by omega⟩ h1
      · rfl
    · simp [hw]

omit h hL in
theorem coeffAt_barVec_of_isSym {l : Vec n} (hs : IsSym l) (z : Fin n) (k : ℤ) :
    coeffAt (barVec l) z k = coeffAt l z k := by
  rw [coeffAt_barVec]
  by_cases h1 : coeffAt l z k = 0
  · by_cases h2 : coeffAt l z (-k) = 0
    · rw [h1, h2]
    · obtain ⟨t, ht, rfl, ht2⟩ := exists_of_coeffAt_ne_zero h2
      have := hs t ht
      rw [ht2, neg_neg] at this
      exact this.symm
  · obtain ⟨t, ht, rfl, rfl⟩ := exists_of_coeffAt_ne_zero h1
    exact hs t ht

omit h hL in
theorem bar_ev_kl (l : Vec n) :
    hb.bar (ev (hb.kl ∘ tb.elt cs) l) = ev (hb.kl ∘ tb.elt cs) (barVec l) := by
  induction l with
  | nil => simp [barVec]
  | cons t l ih =>
    obtain ⟨k, w, c⟩ := t
    simp only [barVec, List.map_cons, ev_cons, map_add, hb.bar_smul, Function.comp_apply,
      hb.bar_kl] at ih ⊢
    rw [ih]
    congr 2
    simp [mon, barRing]

omit h hL in
theorem bar_ev_kl_of_isSym {l : Vec n} (hs : IsSym l) :
    hb.bar (ev (hb.kl ∘ tb.elt cs) l) = ev (hb.kl ∘ tb.elt cs) l := by
  rw [bar_ev_kl hb]
  exact ev_eq_of_coeffAt (coeffAt_barVec_of_isSym hs)

omit h hL in
theorem mon_neg (k c : ℤ) : mon k (-c) = -mon k c := by
  simp [mon]

omit h hL in
theorem ev_expandK {b c : Fin n → H} {K : Fin n → Vec n} (hK : ∀ z, ev b (K z) = c z)
    (m : Vec n) : ev b (expandK K m) = ev c m := by
  induction m with
  | nil => simp [expandK]
  | cons t m ih =>
    simp only [expandK, List.flatMap_cons, ev_append, ev_scale] at ih ⊢
    rw [ih, hK, ev_cons]

section Rec

variable {K : Fin n → Vec n} {μ : B → Fin n → Vec n} (hok : tb.KLRecOK K μ)
include hok

/-- **The Kazhdan–Lusztig elements**: if `tb.KLRecOK K μ`, the expansion of `c_w` in the
standard basis is `K w`. -/
theorem kl_eq_rec (w : Fin n) : hb.kl (tb.elt cs w) = ev (hb.basis ∘ tb.elt cs) (K w) := by
  induction w using WellFoundedLT.induction with
  | _ w ih => ?_
  have hpar := hok.2.2.1 w
  unfold Tables.ParOK at hpar
  split at hpar
  · subst hpar
    rw [← ev_canon, hok.1, h.elt_one, hb.kl_one]
    simp [h.elt_one, hb.basis_one, mon_zero_one]
  · rename_i i rest hw
    obtain ⟨hlt, hlen, hhead, hrest, hsym⟩ := hpar
    have hnd : ¬tb.len (tb.sm i (tb.sm i w)) < tb.len (tb.sm i w) := by
      rw [h.sm_sm]
      omega
    have hk := congrArg (ev (hb.basis ∘ tb.elt cs)) (hok.2.2.2 i (h.gens i) _ hnd)
    rw [ev_canon, ev_canon, h.ev_lCT hb hL, ← ih _ hlt] at hk
    obtain ⟨tl, htl⟩ : ∃ tl, μ i (tb.sm i w) = (0, w, 1) :: tl := by
      cases hm : μ i (tb.sm i w) with
      | nil => rw [hm] at hhead; simp at hhead
      | cons a tl => rw [hm] at hhead; simp at hhead; exact ⟨tl, by rw [hhead]⟩
    rw [htl] at hrest hsym
    simp only [List.tail_cons] at hrest hsym
    have hexp : ev (hb.basis ∘ tb.elt cs) (expandK K tl) = ev (hb.kl ∘ tb.elt cs) tl := by
      clear hk hsym htl
      induction tl with
      | nil => simp [expandK]
      | cons t tl ih' =>
        simp only [expandK, List.flatMap_cons, ev_append, ev_scale] at ih' ⊢
        rw [← ih t.2.1 (hrest t List.mem_cons_self),
          ih' (fun t ht => hrest t (List.mem_cons_of_mem _ ht)), ev_cons]
        rfl
    rw [htl, expandK, List.flatMap_cons, ← expandK, ev_append, ev_scale, hexp, mon_zero_one,
      one_smul] at hk
    have hX : ev (hb.basis ∘ tb.elt cs) (K w) =
        hb.kl (cs.simple i) * hb.kl (tb.elt cs (tb.sm i w)) - ev (hb.kl ∘ tb.elt cs) tl := by
      rw [hk]
      abel
    refine h.eq_kl_of_isKLVec hb (hok.2.1 w) ?_
    rw [hX, map_sub, map_mul, hb.bar_kl, hb.bar_kl, bar_ev_kl_of_isSym hb hsym]

theorem ev_expandK_rec (m : Vec n) :
    ev (hb.basis ∘ tb.elt cs) (expandK K m) = ev (hb.kl ∘ tb.elt cs) m :=
  ev_expandK (fun z => (h.kl_eq_rec hb hL hok z).symm) m

/-- `c_s c_w`, read in the Kazhdan–Lusztig basis: `tb.μF μ`. -/
theorem kl_mul_kl_rec (i : B) (w : Fin n) :
    hb.kl (cs.simple i) * hb.kl (tb.elt cs w) = ev (hb.kl ∘ tb.elt cs) (tb.μF μ i w) := by
  unfold Tables.μF
  split_ifs with hd
  · have hd' := (h.isLeftDescent_iff i w).mpr hd
    rw [hb.kl_simple, add_mul, hb.simple_mul_kl_of_isLeftDescent hd', smul_mul_assoc, one_mul]
    simp [mon, hL]
  · have hk := congrArg (ev (hb.basis ∘ tb.elt cs)) (hok.2.2.2 i (h.gens i) w hd)
    rw [ev_canon, ev_canon, h.ev_lCT hb hL, ← h.kl_eq_rec hb hL hok w,
      h.ev_expandK_rec hb hL hok] at hk
    exact hk

/-- `tb.lCF μ i` is left multiplication by `c_{s_i}` in the Kazhdan–Lusztig basis. -/
theorem ev_lCF (i : B) (l : Vec n) :
    ev (hb.kl ∘ tb.elt cs) (tb.lCF μ i l) = hb.kl (cs.simple i) * ev (hb.kl ∘ tb.elt cs) l := by
  rw [Tables.lCF, ev_canon, ev_flatMap]
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih, ev_scale, ← h.kl_mul_kl_rec hb hL hok, ev_cons,
      mul_add, mul_smul_comm, Function.comp_apply]

/-- **The products**: if `tb.ProdOK μ P`, then `P x y` is `c_x c_y` in the Kazhdan–Lusztig
basis. -/
theorem ev_prod {P : Fin n → Fin n → Vec n} (hP : tb.ProdOK μ P) (x y : Fin n) :
    ev (hb.kl ∘ tb.elt cs) (P x y) = hb.kl (tb.elt cs x) * hb.kl (tb.elt cs y) := by
  induction x using WellFoundedLT.induction with
  | _ w ih => ?_
  have hc := congrArg (ev (hb.kl ∘ tb.elt cs)) (hP y w)
  rw [ev_canon, ev_canon] at hc
  rw [← hc]
  have hpar := hok.2.2.1 w
  unfold Tables.ParOK at hpar
  unfold Tables.recStep
  split
  · rename_i hw
    rw [hw] at hpar
    simp only at hpar
    subst hpar
    simp [h.elt_one, hb.kl_one, mon_zero_one]
  · rename_i i rest hw
    rw [hw] at hpar
    simp only at hpar
    obtain ⟨hlt, hlen, hhead, hrest, -⟩ := hpar
    have hnd : ¬tb.len (tb.sm i (tb.sm i w)) < tb.len (tb.sm i w) := by
      rw [h.sm_sm]
      omega
    have hμ := h.kl_mul_kl_rec hb hL hok i (tb.sm i w)
    simp only [Tables.μF, hnd, ↓reduceIte] at hμ
    obtain ⟨tl, htl⟩ : ∃ tl, μ i (tb.sm i w) = (0, w, 1) :: tl := by
      cases hm : μ i (tb.sm i w) with
      | nil => rw [hm] at hhead; simp at hhead
      | cons a tl => rw [hm] at hhead; simp at hhead; exact ⟨tl, by rw [hhead]⟩
    rw [htl] at hμ hrest
    simp only [List.tail_cons] at hrest
    have key : ∀ tl' : Vec n, (∀ t ∈ tl', t.2.1.val < w.val) →
        (tl'.map fun t => ev (hb.kl ∘ tb.elt cs) (scale t.1 (-t.2.2) (P t.2.1 y))).sum =
          -(ev (hb.kl ∘ tb.elt cs) tl' * hb.kl (tb.elt cs y)) := by
      intro tl' htl'
      induction tl' with
      | nil => simp
      | cons t tl' ih' =>
        rw [List.map_cons, List.sum_cons, ih' (fun t ht => htl' t (List.mem_cons_of_mem _ ht)),
          ev_scale, ih t.2.1 (htl' t List.mem_cons_self), ev_cons, add_mul, neg_add, mon_neg,
          neg_smul, smul_mul_assoc]
        rfl
    rw [htl, List.tail_cons, ev_append, h.ev_lCF hb hL hok, ih _ hlt, ← mul_assoc, hμ, ev_cons,
      mon_zero_one, one_smul, ev_flatMap, key tl hrest, add_mul, Function.comp_apply]
    abel

/-- `h_{s,w,·}` is read off `tb.μF μ`. -/
theorem h_simple (D : KLData hb) (i : B) (w : Fin n) :
    D.h (cs.simple i) (tb.elt cs w) = toF (tb.elt cs) (tb.μF μ i w) := by
  refine Finsupp.ext fun z => ?_
  rw [D.h_apply]
  refine (hb.eq_klStructConst ?_ z).symm
  rw [← ev_eq_linearCombination, h.kl_mul_kl_rec hb hL hok]

/-- `a ←_L b` from the table. -/
theorem arrowL_of (D : KLData hb) {a b : Fin n} (hab : tb.arrowOK μ a b = true) :
    D.arrowL (tb.elt cs a) (tb.elt cs b) := by
  unfold Tables.arrowOK at hab
  rw [List.any_eq_true] at hab
  obtain ⟨i, -, hi⟩ := hab
  rw [List.any_eq_true] at hi
  obtain ⟨t, -, htt⟩ := hi
  rw [decide_eq_true_iff] at htt
  refine ⟨i, fun h0 => htt.2 ?_⟩
  have := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff t.1) h0
  simp only [h.h_simple hb hL hok D, coeff_toF h.injective] at this
  simpa using this

/-- `a ≤_L b` from a chain in the table. -/
theorem leL_of_pathOK (D : KLData hb) :
    ∀ (l : List (Fin n)) (a : Fin n), tb.pathOK μ a l = true →
      D.leL (tb.elt cs a) (tb.elt cs ((a :: l).getLast (List.cons_ne_nil _ _))) := by
  intro l
  induction l with
  | nil => intro a _; exact Relation.ReflTransGen.refl
  | cons b l ih =>
    intro a hab
    simp only [Tables.pathOK, Bool.and_eq_true] at hab
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact Relation.ReflTransGen.head (h.arrowL_of hb hL hok D hab.1) (ih b hab.2)

end Rec

end Tables.Realizes

end Compute

end LusztigBound
