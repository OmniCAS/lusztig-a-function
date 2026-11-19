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

/-- `ℓ(w) ≤ k + 1` iff `ℓ(w) ≤ k` or `ℓ(sw) ≤ k` for some simple reflection `s`. -/
theorem length_le_succ_iff (cs : CoxeterSystem M W) (w : W) (k : ℕ) :
    cs.length w ≤ k + 1 ↔ cs.length w ≤ k ∨ ∃ i, cs.length (cs.simple i * w) ≤ k := by
  constructor
  · intro h
    by_cases hk : cs.length w ≤ k
    · exact Or.inl hk
    · have hw : w ≠ 1 := by
        rintro rfl
        simp at hk
      obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
      have := cs.isLeftDescent_iff.mp hi
      exact Or.inr ⟨i, by omega⟩
  · rintro (h | ⟨i, h⟩)
    · omega
    · rcases cs.length_simple_mul w i with h' | h' <;> omega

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

theorem length_le_iff (k : ℕ) (w : Fin n) : cs.length (tb.elt cs w) ≤ k ↔ tb.ball k w = true := by
  induction k generalizing w with
  | zero =>
    rw [Nat.le_zero, cs.length_eq_zero_iff, Tables.ball, decide_eq_true_iff, ← h.elt_one,
      h.injective.eq_iff]
  | succ k ih =>
    rw [length_le_succ_iff, Tables.ball, Bool.or_eq_true, List.any_eq_true, ih]
    simp only [← h.sm, ih]
    exact or_congr Iff.rfl ⟨fun ⟨i, hi⟩ => ⟨i, h.gens i, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩

theorem length_elt (w : Fin n) : cs.length (tb.elt cs w) = tb.len w := by
  obtain ⟨h1, h2⟩ := h.len w
  apply le_antisymm ((h.length_le_iff _ w).mpr h1)
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  have := (h.length_le_iff _ w).mp (Nat.le_pred_of_lt hlt)
  rw [h2 _ (Nat.pred_lt_of_lt hlt)] at this
  exact Bool.false_ne_true this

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

/-- **The Kazhdan–Lusztig elements**: if `tb.KLOK E μ`, then `c_w` is the expression `E w`. -/
theorem kl_eq {E : Fin n → Expr B} {μ : B → Fin n → Vec n} (hok : tb.KLOK E μ) (w : Fin n) :
    hb.kl (tb.elt cs w) = klExpr hb (E w) := by
  have hδ := hb.eq_zero_of_bar_eq_of_isNegative (δ := klExpr hb (E w) - hb.kl (tb.elt cs w))
    (by rw [map_sub, bar_klExpr hb, hb.bar_kl]) (fun z => by
      have e : klExpr hb (E w) - hb.kl (tb.elt cs w) =
          (klExpr hb (E w) - hb.basis (tb.elt cs w)) -
            (hb.kl (tb.elt cs w) - hb.basis (tb.elt cs w)) := by
        abel
      rw [e, map_sub, Finsupp.sub_apply]
      refine IsNegative.sub ?_ (hb.isNegative_repr_kl_sub _ z)
      obtain ⟨y, rfl⟩ := h.surjective z
      rw [← h.ev_klVec hb hL, map_sub, Finsupp.sub_apply, hb.basis.repr_self, repr_ev]
      intro m hm
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_toF h.injective,
        h.coeff_single_elt]
      by_cases hc : coeffAt (tb.klVec (E w)) y m = 0
      · rw [hc]
        by_cases hyw : y = w ∧ m = 0
        · obtain ⟨rfl, rfl⟩ := hyw
          exact absurd (hok.1 y).1 (by rw [hc]; decide)
        · simp only [hyw, ↓reduceIte, sub_zero]
      · obtain ⟨t, ht, rfl, rfl⟩ := exists_of_coeffAt_ne_zero hc
        rw [(hok.1 w).2 t ht hm, sub_self])
  exact (sub_eq_zero.mp hδ).symm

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

/-- The structure constants `h_{x,y,z}` of the Kazhdan–Lusztig datum. -/
theorem h_eq (D : KLData hb) (x y : Fin n) :
    D.h (tb.elt cs x) (tb.elt cs y) = toF (tb.elt cs) (prodC E μ x y) := by
  refine Finsupp.ext fun z => ?_
  rw [D.h_apply]
  refine (hb.eq_klStructConst ?_ z).symm
  rw [← ev_eq_linearCombination, h.ev_prodC hb hL hok]

/-- **The coefficients of the `h_{x,y,z}`**, computed by the kernel. -/
theorem coeff_h (D : KLData hb) (x y z : Fin n) (m : ℤ) :
    (D.h (tb.elt cs x) (tb.elt cs y) (tb.elt cs z)).coeff m = coeffAt (prodC E μ x y) z m := by
  rw [h.h_eq hb hL hok D, coeff_toF h.injective]

/-- **The a-function**: if no monomial `v^k c_z` with `k > A(z)` occurs in any `c_x c_y`, and
`v^{A(z)} c_z` occurs in `c_{x₀} c_{y₀}`, then `a(z) = A(z)`. -/
theorem a_eq (D : KLData hb) {A : Fin n → ℕ}
    (hA : ∀ x y : Fin n, ∀ t ∈ prodC E μ x y, t.1 ≤ (A t.2.1 : ℤ))
    {z : Fin n} (x₀ y₀ : Fin n) (h₀ : coeffAt (prodC E μ x₀ y₀) z (A z) ≠ 0) :
    D.a (tb.elt cs z) = A z := by
  apply le_antisymm
  · obtain ⟨x, y, hxy⟩ := D.a_attained (tb.elt cs z)
    obtain ⟨x, rfl⟩ := h.surjective x
    obtain ⟨y, rfl⟩ := h.surjective y
    rw [h.coeff_h hb hL hok D] at hxy
    obtain ⟨t, ht, rfl, ht'⟩ := exists_of_coeffAt_ne_zero hxy
    have := hA x y t ht
    omega
  · have := D.a_bound _ _ _ _ (by rw [h.coeff_h hb hL hok D]; exact h₀)
    exact_mod_cast this

end Tables.Realizes

end Compute

end LusztigBound
