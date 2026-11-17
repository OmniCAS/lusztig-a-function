/-
Paths for left multiplication (§2 and §4 of Q. Tang, *Lusztig's sharp bound for Hecke algebras*,
hexagon:2611.00210).

To compute `T_a T_y` with `a = s_m ⋯ s_1`, start at `y` and apply `s_1, …, s_m` on the left. At
each step a *crossing* replaces the state `w` by `s w`; if `s w < w`, a *fold* may instead leave
the state unchanged and contributes `ξ_s`. A path is a list of steps `(s, fold?)`; its fold
weight is the sum of the `L(s)` over its folds.

* The coefficient of `T_z` in `T_{s_m} ⋯ T_{s_1} T_y` has degree `n` iff the largest fold weight
  of a path from `y` to `z` is `n` (`exists_isLPath_of_top`, `exists_top_of_isLPath`).
* Every state of a path of fold weight `D` (the maximum) has the same continuation cone as the
  starting point (Lemma 4.2, last assertion).
* Multiplying every state on the right by `c` gives a path again if every fold survives
  (`IsLPath.mul_right`).
-/
import LusztigBound.Sharp.Maximal

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u₁ v₁ w₁

variable {B : Type u₁} {W : Type v₁} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Paths -/

/-- One step of a path: a fold keeps the state, a crossing multiplies it by `s` on the left. -/
def lstep (w : W) (st : B × Bool) : W :=
  if st.2 then w else cs.simple st.1 * w

/-- The end point of the path `p` starting at `y`. -/
def lend (y : W) (p : List (B × Bool)) : W :=
  p.foldl (lstep cs) y

/-- A path is legal if every fold happens at a left descent of the current state. -/
def IsLPath : W → List (B × Bool) → Prop
  | _, [] => True
  | y, st :: p => (st.2 = true → cs.IsLeftDescent y st.1) ∧ IsLPath (lstep cs y st) p

/-- The letters of a path, in the order in which they are applied. -/
def letters (p : List (B × Bool)) : List B :=
  p.map Prod.fst

theorem lstep_fold (w : W) (s : B) : lstep cs w (s, true) = w := by
  simp [lstep]

theorem lstep_cross (w : W) (s : B) : lstep cs w (s, false) = cs.simple s * w := by
  simp [lstep]

theorem lend_nil (y : W) : lend cs y [] = y := rfl

theorem lend_cons (y : W) (st : B × Bool) (p : List (B × Bool)) :
    lend cs y (st :: p) = lend cs (lstep cs y st) p := rfl

theorem lend_append (y : W) (p₁ p₂ : List (B × Bool)) :
    lend cs y (p₁ ++ p₂) = lend cs (lend cs y p₁) p₂ := by
  unfold lend
  rw [List.foldl_append]

theorem isLPath_nil (y : W) : IsLPath cs y [] := trivial

theorem isLPath_cons {y : W} {st : B × Bool} {p : List (B × Bool)} :
    IsLPath cs y (st :: p) ↔
      (st.2 = true → cs.IsLeftDescent y st.1) ∧ IsLPath cs (lstep cs y st) p := Iff.rfl

theorem isLPath_append : ∀ (p₁ p₂ : List (B × Bool)) (y : W),
    IsLPath cs y (p₁ ++ p₂) ↔ IsLPath cs y p₁ ∧ IsLPath cs (lend cs y p₁) p₂
  | [], p₂, y => by
    rw [List.nil_append, lend_nil]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | st :: p₁, p₂, y => by
    rw [List.cons_append, isLPath_cons, isLPath_cons, lend_cons,
      isLPath_append p₁ p₂ (lstep cs y st), and_assoc]

theorem letters_cons (st : B × Bool) (p : List (B × Bool)) :
    letters (st :: p) = st.1 :: letters p := rfl

theorem letters_append (p₁ p₂ : List (B × Bool)) :
    letters (p₁ ++ p₂) = letters p₁ ++ letters p₂ := by
  unfold letters
  rw [List.map_append]

variable {cs}

/-- The fold weight of a path: the sum of `L(s)` over its folds. -/
def lweight (L : WeightFunction cs) (p : List (B × Bool)) : ℕ :=
  (p.map fun st => if st.2 then L (cs.simple st.1) else 0).sum

theorem lweight_nil (L : WeightFunction cs) : lweight L [] = 0 := rfl

theorem lweight_cons (L : WeightFunction cs) (st : B × Bool) (p : List (B × Bool)) :
    lweight L (st :: p) = (if st.2 then L (cs.simple st.1) else 0) + lweight L p := by
  unfold lweight
  rw [List.map_cons, List.sum_cons]

theorem lweight_append (L : WeightFunction cs) (p₁ p₂ : List (B × Bool)) :
    lweight L (p₁ ++ p₂) = lweight L p₁ + lweight L p₂ := by
  unfold lweight
  rw [List.map_append, List.sum_append]

variable (cs)

/-- Multiplying every state of a path on the right by `c` gives a path with the same steps,
provided every fold survives: `s` is still a left descent of `w c` at each fold `(w, s)`. -/
theorem IsLPath.mul_right (c : W) : ∀ (p : List (B × Bool)) (y : W), IsLPath cs y p →
    (∀ (p₁ p₂ : List (B × Bool)) (s : B), p = p₁ ++ (s, true) :: p₂ →
      cs.IsLeftDescent (lend cs y p₁ * c) s) →
    IsLPath cs (y * c) p ∧ lend cs (y * c) p = lend cs y p * c
  | [], y, _, _ => ⟨trivial, rfl⟩
  | (s, b) :: p, y, hp, hfold => by
    obtain ⟨h1, h2⟩ := hp
    cases b with
    | false =>
      rw [lstep_cross] at h2
      have ih := IsLPath.mul_right c p (cs.simple s * y) h2 (fun p₁ p₂ s' e => by
        have := hfold ((s, false) :: p₁) p₂ s' (by rw [e]; rfl)
        rwa [lend_cons, lstep_cross] at this)
      refine ⟨⟨fun hb => absurd hb (by simp), ?_⟩, ?_⟩
      · rw [lstep_cross, ← mul_assoc]
        exact ih.1
      · rw [lend_cons, lend_cons, lstep_cross, lstep_cross, ← mul_assoc]
        exact ih.2
    | true =>
      rw [lstep_fold] at h2
      have ih := IsLPath.mul_right c p y h2 (fun p₁ p₂ s' e => by
        have := hfold ((s, true) :: p₁) p₂ s' (by rw [e]; rfl)
        rwa [lend_cons, lstep_fold] at this)
      refine ⟨⟨fun _ => ?_, ?_⟩, ?_⟩
      · have := hfold [] p s rfl
        rwa [lend_nil] at this
      · rw [lstep_fold]
        exact ih.1
      · rw [lend_cons, lend_cons, lstep_fold, lstep_fold]
        exact ih.2

/-! ### Paths and the coefficients of `T_{s_m} ⋯ T_{s_1} T_y` -/

variable {cs}
variable {L : WeightFunction cs} {H : Type w₁} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-- If `p + q` has degree `n`, where `p` and `q` are zero or have positive leading
coefficients, then `p` or `q` has degree `n`. -/
theorem PosLead.top_or_top_of_add {p q : ℤ[T;T⁻¹]} {n : ℤ} (hp : PosLead p) (hq : PosLead q)
    (h : Top (p + q) n) : Top p n ∨ Top q n := by
  have hp' := hp.degLE_of_add hq h.2
  have hq' := hp.degLE_of_add' hq h.2
  have hc := h.1
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hc
  have h1 := hp.coeff_nonneg hp'
  have h2 := hq.coeff_nonneg hq'
  by_cases h0 : p.coeff n = 0
  · right
    rw [h0, zero_add] at hc
    exact ⟨hc, hq'⟩
  · left
    exact ⟨lt_of_le_of_ne h1 (Ne.symm h0), hp'⟩

/-- If `ξ_s q` has degree `n`, then `q` has degree `n - L(s)`. -/
theorem top_of_top_xi_mul {q : ℤ[T;T⁻¹]} {n : ℤ} (s : B) (hq : PosLead q)
    (h : Top (L.xi s * q) n) : Top q (n - (L (cs.simple s) : ℤ)) := by
  rcases hq with rfl | ⟨e, he⟩
  · rw [mul_zero] at h
    exact absurd rfl h.ne_zero
  · have h' := (L.monicDeg_xi s).top.mul he
    have := h.unique h'
    rw [this]
    simpa using he

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-- `T_{s_m} ⋯ T_{s_1} X` for the letters `s_1, …, s_m` (applied in this order). -/
noncomputable def lprod (ω : List B) (X : H) : H :=
  ω.foldl (fun acc s => hb.basis (cs.simple s) * acc) X

theorem lprod_nil (X : H) : hb.lprod [] X = X := rfl

theorem lprod_cons (s : B) (ω : List B) (X : H) :
    hb.lprod (s :: ω) X = hb.lprod ω (hb.basis (cs.simple s) * X) := rfl

theorem lprod_add : ∀ (ω : List B) (X Y : H), hb.lprod ω (X + Y) = hb.lprod ω X + hb.lprod ω Y
  | [], _, _ => rfl
  | s :: ω, X, Y => by rw [lprod_cons, lprod_cons, lprod_cons, mul_add, lprod_add ω]

theorem lprod_smul : ∀ (ω : List B) (a : ℤ[T;T⁻¹]) (X : H),
    hb.lprod ω (a • X) = a • hb.lprod ω X
  | [], _, _ => rfl
  | s :: ω, a, X => by rw [lprod_cons, lprod_cons, mul_smul_comm, lprod_smul ω]

theorem lprod_zero (ω : List B) : hb.lprod ω (0 : H) = 0 := by
  have h := hb.lprod_smul ω 0 (0 : H)
  rwa [zero_smul, zero_smul] at h

/-- `T_{s_m} ⋯ T_{s_1} X` is `T_{s_m} ⋯ T_{s_1}` times `X`. -/
theorem lprod_eq : ∀ (ω : List B) (X : H), hb.lprod ω X = hb.wordBasis ω.reverse * X
  | [], X => by rw [lprod_nil, List.reverse_nil, wordBasis_nil, one_mul]
  | s :: ω, X => by
    rw [lprod_cons, lprod_eq ω, List.reverse_cons, wordBasis_append_singleton, mul_assoc]

/-- For a reduced word, `T_{s_m} ⋯ T_{s_1} T_y = T_a T_y` with `a = s_m ⋯ s_1`. -/
theorem lprod_of_isReduced {ω : List B} (hω : cs.IsReduced ω.reverse) (y : W) :
    hb.lprod ω (hb.basis y) = hb.basis (cs.wordProd ω.reverse) * hb.basis y := by
  rw [lprod_eq, hb.wordBasis_of_isReduced _ hω]

theorem posCoeff_lprod : ∀ (ω : List B) {X : H}, hb.PosCoeff X → hb.PosCoeff (hb.lprod ω X)
  | [], _, h => h
  | s :: ω, _, h => by
    rw [lprod_cons]
    exact posCoeff_lprod ω ((hb.posCoeff_basis _).mul h)

open Classical in
/-- The first step: `T_s T_y = T_{sy}`, plus `ξ_s T_y` if `s y < y`. -/
theorem repr_lprod_cons (s : B) (ω : List B) (y z : W) :
    hb.basis.repr (hb.lprod (s :: ω) (hb.basis y)) z =
      hb.basis.repr (hb.lprod ω (hb.basis (cs.simple s * y))) z +
        if cs.IsLeftDescent y s then L.xi s * hb.basis.repr (hb.lprod ω (hb.basis y)) z
        else 0 := by
  rw [lprod_cons, hb.simple_mul_basis y s, lprod_add, map_add, Finsupp.add_apply]
  congr 1
  split_ifs
  · rw [lprod_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · rw [lprod_zero, map_zero, Finsupp.zero_apply]

/-- A path from `y` to `z` of fold weight `n` gives a term of degree `n` in the coefficient of
`T_z` in `T_{s_m} ⋯ T_{s_1} T_y`: this coefficient has degree at least `n`. -/
theorem exists_top_of_isLPath : ∀ (p : List (B × Bool)) (y : W), IsLPath cs y p →
    ∃ d : ℤ, (lweight L p : ℤ) ≤ d ∧
      Top (hb.basis.repr (hb.lprod (letters p) (hb.basis y)) (lend cs y p)) d
  | [], y, _ => by
    refine ⟨0, by simp [lweight_nil], ?_⟩
    rw [letters, List.map_nil, lprod_nil, lend_nil, hb.basis.repr_self, Finsupp.single_eq_same]
    exact monicDeg_one.top
  | (s, b) :: p, y, hp => by
    classical
    obtain ⟨h1, h2⟩ := hp
    rw [letters_cons, hb.repr_lprod_cons, lend_cons, lweight_cons]
    have hpos1 : ∀ z, PosLead (hb.basis.repr (hb.lprod (letters p)
        (hb.basis (cs.simple s * y))) z) :=
      fun z => hb.posCoeff_lprod _ (hb.posCoeff_basis _) z
    have hpos2 : ∀ z, PosLead (hb.basis.repr (hb.lprod (letters p) (hb.basis y)) z) :=
      fun z => hb.posCoeff_lprod _ (hb.posCoeff_basis _) z
    cases b with
    | false =>
      rw [lstep_cross] at h2 ⊢
      obtain ⟨d, hd, htop⟩ := exists_top_of_isLPath p (cs.simple s * y) h2
      have hq : PosLead (if cs.IsLeftDescent y s then
          L.xi s * hb.basis.repr (hb.lprod (letters p) (hb.basis y))
            (lend cs (cs.simple s * y) p) else 0) := by
        split_ifs
        · exact (L.posLead_xi s).mul (hpos2 _)
        · exact posLead_zero
      obtain ⟨m, hm, htop'⟩ := htop.exists_top_add hq
      refine ⟨m, ?_, htop'⟩
      simp only [Bool.false_eq_true, ite_false, zero_add]
      omega
    | true =>
      have hdesc := h1 rfl
      rw [lstep_fold] at h2 ⊢
      obtain ⟨d, hd, htop⟩ := exists_top_of_isLPath p y h2
      rw [ite_eq_left hdesc]
      have hterm := (L.monicDeg_xi s).top.mul htop
      obtain ⟨m, hm, htop'⟩ := hterm.exists_top_add' (hpos1 (lend cs y p))
      refine ⟨m, ?_, htop'⟩
      simp only [ite_true]
      push_cast
      omega

/-- Conversely, if the coefficient of `T_z` in `T_{s_m} ⋯ T_{s_1} T_y` has degree `n`, there is
a path from `y` to `z` with these letters and fold weight `n` (Lemma 2.1: the degree is the
largest fold weight). -/
theorem exists_isLPath_of_top : ∀ (ω : List B) (y z : W) (n : ℤ),
    Top (hb.basis.repr (hb.lprod ω (hb.basis y)) z) n →
    ∃ p : List (B × Bool), letters p = ω ∧ IsLPath cs y p ∧ lend cs y p = z ∧
      (lweight L p : ℤ) = n
  | [], y, z, n, h => by
    classical
    rw [lprod_nil, hb.basis.repr_self, Finsupp.single_apply] at h
    by_cases hyz : y = z
    · rw [ite_eq_left hyz] at h
      have hn : n = 0 := h.unique monicDeg_one.top
      exact ⟨[], rfl, trivial, hyz, by rw [hn]; rfl⟩
    · rw [ite_eq_right hyz] at h
      exact absurd rfl h.ne_zero
  | s :: ω, y, z, n, h => by
    classical
    rw [hb.repr_lprod_cons] at h
    have hpos1 : PosLead (hb.basis.repr (hb.lprod ω (hb.basis (cs.simple s * y))) z) :=
      hb.posCoeff_lprod _ (hb.posCoeff_basis _) z
    have hpos2 : PosLead (hb.basis.repr (hb.lprod ω (hb.basis y)) z) :=
      hb.posCoeff_lprod _ (hb.posCoeff_basis _) z
    have cross : Top (hb.basis.repr (hb.lprod ω (hb.basis (cs.simple s * y))) z) n →
        ∃ p : List (B × Bool), letters p = s :: ω ∧ IsLPath cs y p ∧ lend cs y p = z ∧
          (lweight L p : ℤ) = n := by
      intro h'
      obtain ⟨p, hp1, hp2, hp3, hp4⟩ := exists_isLPath_of_top ω (cs.simple s * y) z n h'
      refine ⟨(s, false) :: p, by rw [letters_cons, hp1], ⟨fun hb' => absurd hb' (by simp), ?_⟩,
        ?_, ?_⟩
      · rw [lstep_cross]
        exact hp2
      · rw [lend_cons, lstep_cross]
        exact hp3
      · rw [lweight_cons]
        simpa using hp4
    by_cases hd : cs.IsLeftDescent y s
    · rw [ite_eq_left hd] at h
      rcases PosLead.top_or_top_of_add hpos1 ((L.posLead_xi s).mul hpos2) h with h' | h'
      · exact cross h'
      · have h'' := top_of_top_xi_mul s hpos2 h'
        obtain ⟨p, hp1, hp2, hp3, hp4⟩ := exists_isLPath_of_top ω y z _ h''
        refine ⟨(s, true) :: p, by rw [letters_cons, hp1], ⟨fun _ => hd, ?_⟩, ?_, ?_⟩
        · rw [lstep_fold]
          exact hp2
        · rw [lend_cons, lstep_fold]
          exact hp3
        · rw [lweight_cons]
          simp only [ite_true]
          push_cast
          omega
    · rw [ite_eq_right hd, add_zero] at h
      exact cross h

/-! ### The states of a maximal path -/

/-- **Lemma 4.2**, last assertion: every state of a path of fold weight `D` for a reduced
expression has the same continuation cone as the starting point. -/
theorem cone_lend_eq {D : ℕ} (hD : hb.IsBound D) {y : W} {p₁ p₂ : List (B × Bool)}
    (hred : cs.IsReduced (letters (p₁ ++ p₂)).reverse) (hp : IsLPath cs y (p₁ ++ p₂))
    (hw : lweight L (p₁ ++ p₂) = D) : cone cs y = cone cs (lend cs y p₁) := by
  rw [isLPath_append] at hp
  obtain ⟨hp1, hp2⟩ := hp
  rw [letters_append, List.reverse_append] at hred
  have hred2 : cs.IsReduced (letters p₂).reverse := by
    have h := hred.take (letters p₂).reverse.length
    rwa [List.take_left'] at h
  have hred1 : cs.IsReduced (letters p₁).reverse := by
    have h := hred.drop (letters p₂).reverse.length
    rwa [List.drop_left'] at h
  -- `a = h k` with `k = π(p₁)`, `h = π(p₂)`
  have hlen : cs.length (cs.wordProd (letters p₂).reverse * cs.wordProd (letters p₁).reverse) =
      cs.length (cs.wordProd (letters p₂).reverse) + cs.length (cs.wordProd (letters p₁).reverse) := by
    have h0 : cs.length (cs.wordProd ((letters p₂).reverse ++ (letters p₁).reverse)) =
        ((letters p₂).reverse ++ (letters p₁).reverse).length := hred
    have h1 : cs.length (cs.wordProd (letters p₁).reverse) = (letters p₁).reverse.length := hred1
    have h2 : cs.length (cs.wordProd (letters p₂).reverse) = (letters p₂).reverse.length := hred2
    rw [cs.wordProd_append] at h0
    rw [h0, h1, h2, List.length_append]
  obtain ⟨n₁, hn₁, htop₁⟩ := hb.exists_top_of_isLPath p₁ y hp1
  obtain ⟨n₂, hn₂, htop₂⟩ := hb.exists_top_of_isLPath p₂ (lend cs y p₁) hp2
  rw [hb.lprod_of_isReduced hred1] at htop₁
  rw [hb.lprod_of_isReduced hred2] at htop₂
  have hle := (hb.degree_add_le_of_top hD hlen htop₁ htop₂).1
  rw [lweight_append] at hw
  have hsum : n₁ + n₂ = D := by
    have : ((lweight L p₁ + lweight L p₂ : ℕ) : ℤ) = (D : ℤ) := by rw [hw]
    push_cast at this
    omega
  have hcut : hb.Cut D (cs.wordProd (letters p₂).reverse) (cs.wordProd (letters p₁).reverse) y
      (lend cs y p₁) (lend cs (lend cs y p₁) p₂) := ⟨hlen, n₁, n₂, htop₁, htop₂, hsum⟩
  exact (hcut.cone_eq hD).1

end HeckeBasis

end LusztigBound
