/-
Coefficients of maximal degree and continuation cones (Lemmas 4.1 and 4.2 of Q. Tang,
*Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210).

`D` is a bound. If `deg f_{x,b,c} = D`, then `b` and `c` have the same continuation cone
(Lemma 4.1). If `x = h k` is reduced and `deg f_{k,b,d} + deg f_{h,d,c} = D`, then `b`, `d` and
`c` have the same continuation cone (Lemma 4.2).
-/
import LusztigBound.Sharp.Cone
import LusztigBound.Sharp.Reduction

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u₁ v₁ w₁

variable {B : Type u₁} {W : Type v₁} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w₁} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-! ### More on leading coefficients -/

/-- Adding a polynomial with positive leading coefficient to a polynomial of degree `d` gives a
polynomial of degree at least `d`. -/
theorem Top.exists_top_add {p q : ℤ[T;T⁻¹]} {d : ℤ} (hp : Top p d) (hq : PosLead q) :
    ∃ m : ℤ, d ≤ m ∧ Top (p + q) m := by
  rcases hq with rfl | ⟨e, he⟩
  · exact ⟨d, le_refl d, by rwa [add_zero]⟩
  · exact ⟨max d e, le_max_left d e, hp.add he⟩

theorem Top.exists_top_add' {p q : ℤ[T;T⁻¹]} {d : ℤ} (hp : Top p d) (hq : PosLead q) :
    ∃ m : ℤ, d ≤ m ∧ Top (q + p) m := by
  rw [add_comm]
  exact hp.exists_top_add hq

/-- If moreover the sum has degree `≤ d`, it has degree `d`. -/
theorem Top.add_of_degLE {p q : ℤ[T;T⁻¹]} {d : ℤ} (hp : Top p d) (hq : PosLead q)
    (h : DegLE (p + q) d) : Top (p + q) d := by
  obtain ⟨m, hm, htop⟩ := hp.exists_top_add hq
  have := htop.le_of_degLE h
  have hmd : m = d := le_antisymm this hm
  rwa [hmd] at htop

theorem Top.add_of_degLE' {p q : ℤ[T;T⁻¹]} {d : ℤ} (hp : Top p d) (hq : PosLead q)
    (h : DegLE (q + p) d) : Top (q + p) d := by
  rw [add_comm] at h ⊢
  exact hp.add_of_degLE hq h

namespace HeckeBasis

variable (hb : HeckeBasis cs L H)

/-! ### Right multiplication of the second index by a simple reflection -/

open Classical in
/-- If `b s > b`, then `f_{x,bs,z} = f_{x,b,zs} + ξ_s f_{x,b,z}`, the second term only if
`z s < z`: take the coefficient of `T_z` in `T_x T_{bs} = (T_x T_b) T_s`. -/
theorem structConst_mul_simple (x z : W) {b : W} {s : B} (hbs : ¬cs.IsRightDescent b s) :
    hb.structConst x (b * cs.simple s) z =
      hb.structConst x b (z * cs.simple s) +
        if cs.IsRightDescent z s then L.xi s * hb.structConst x b z else 0 := by
  unfold HeckeBasis.structConst
  rw [← hb.basis_mul_simple_of_not_isRightDescent hbs, ← mul_assoc, hb.repr_mul_simple]

/-- `f_{hk,b,c} = ∑_d f_{k,b,d} f_{h,d,c}` when `ℓ(hk) = ℓ(h) + ℓ(k)`. -/
theorem structConst_mul_eq_sum {h k : W} (hlen : cs.length (h * k) = cs.length h + cs.length k)
    (b c : W) :
    hb.structConst (h * k) b c =
      ∑ d ∈ (hb.basis.repr (hb.basis k * hb.basis b)).support,
        hb.structConst k b d * hb.structConst h d c := by
  unfold HeckeBasis.structConst
  rw [← hb.basis_mul_basis h k hlen, mul_assoc, hb.repr_basis_mul]
  rfl

/-- A term of the sum above bounds the degree: if `D` is a bound, `x = h k` is reduced and
`f_{k,b,d}`, `f_{h,d,c}` have degrees `n₁`, `n₂`, then `n₁ + n₂ ≤ D`; if `n₁ + n₂ = D`, then
`f_{hk,b,c}` has degree `D`. -/
theorem degree_add_le_of_top {D : ℕ} (hD : hb.IsBound D) {h k : W}
    (hlen : cs.length (h * k) = cs.length h + cs.length k) {b d c : W} {n₁ n₂ : ℤ}
    (h1 : Top (hb.structConst k b d) n₁) (h2 : Top (hb.structConst h d c) n₂) :
    n₁ + n₂ ≤ D ∧ (n₁ + n₂ = D → Top (hb.structConst (h * k) b c) D) := by
  have hsum := hb.structConst_mul_eq_sum hlen b c
  have hd : d ∈ (hb.basis.repr (hb.basis k * hb.basis b)).support := by
    rw [Finsupp.mem_support_iff]
    exact h1.ne_zero
  have hpos : ∀ d' ∈ (hb.basis.repr (hb.basis k * hb.basis b)).support,
      PosLead (hb.structConst k b d' * hb.structConst h d' c) := fun d' _ =>
    (hb.posLead_structConst k b d').mul (hb.posLead_structConst h d' c)
  have hdeg : DegLE (∑ d' ∈ (hb.basis.repr (hb.basis k * hb.basis b)).support,
      hb.structConst k b d' * hb.structConst h d' c) D := by
    rw [← hsum]
    exact (hb.isBound_iff_degLE D).mp hD _ _ _
  have hterm := h1.mul h2
  refine ⟨hterm.le_of_degLE (PosLead.degLE_of_sum hpos hdeg hd), fun heq => ?_⟩
  rw [hsum]
  rw [heq] at hterm
  exact PosLead.top_sum hpos hdeg hd hterm

/-! ### Lemma 4.1 -/

/-- Lemma 4.1, first step: if `deg f_{x,b,c} = D`, then `s` cannot be a right ascent of `b` and
a right descent of `c`. -/
theorem not_isRightDescent_of_top {D : ℕ} (hD : hb.IsBound D) {x b c : W} {s : B}
    (h : Top (hb.structConst x b c) D) (hbs : ¬cs.IsRightDescent b s) :
    ¬cs.IsRightDescent c s := by
  classical
  intro hcs
  have hexp := hb.structConst_mul_simple x c hbs
  rw [ite_eq_left hcs] at hexp
  have hdeg : DegLE (hb.structConst x b (c * cs.simple s) +
      L.xi s * hb.structConst x b c) D := by
    rw [← hexp]
    exact (hb.isBound_iff_degLE D).mp hD _ _ _
  have hterm := (L.monicDeg_xi s).top.mul h
  have hle := hterm.le_of_degLE
    ((hb.posLead_structConst x b (c * cs.simple s)).degLE_of_add' hterm.posLead hdeg)
  have hpos : (0 : ℤ) < (L (cs.simple s) : ℤ) := by exact_mod_cast L.simple_pos s
  omega

/-- Lemma 4.1: if `deg f_{x,b,c} = D`, then `b` and `c` have the same simple right ascents. -/
theorem isRightDescent_iff_of_top {D : ℕ} (hD : hb.IsBound D) {x b c : W}
    (h : Top (hb.structConst x b c) D) (s : B) :
    cs.IsRightDescent b s ↔ cs.IsRightDescent c s := by
  constructor
  · intro hb'
    by_contra hc
    have h' : Top (hb.structConst x⁻¹ c b) D := by rwa [← hb.structConst_symm' x b c]
    exact hb.not_isRightDescent_of_top hD h' hc hb'
  · intro hc
    by_contra hb'
    exact hb.not_isRightDescent_of_top hD h hb' hc

/-- Lemma 4.1, second step: a common right ascent `s` of `b` and `c` gives
`deg f_{x,bs,cs} = D`. -/
theorem top_mul_simple {D : ℕ} (hD : hb.IsBound D) {x b c : W} {s : B}
    (h : Top (hb.structConst x b c) D) (hbs : ¬cs.IsRightDescent b s)
    (hcs : ¬cs.IsRightDescent c s) :
    Top (hb.structConst x (b * cs.simple s) (c * cs.simple s)) D := by
  classical
  have hdesc : cs.IsRightDescent (c * cs.simple s) s := by
    rw [cs.isRightDescent_iff_not_isRightDescent_mul, mul_assoc, cs.simple_mul_simple_self,
      mul_one]
    exact hcs
  have hexp := hb.structConst_mul_simple x (c * cs.simple s) hbs
  rw [ite_eq_left hdesc, mul_assoc, cs.simple_mul_simple_self, mul_one] at hexp
  rw [hexp]
  refine h.add_of_degLE ((L.posLead_xi s).mul (hb.posLead_structConst _ _ _)) ?_
  rw [← hexp]
  exact (hb.isBound_iff_degLE D).mp hD _ _ _

/-- Lemma 4.1, along an accepted continuation: if `deg f_{x,b,c} = D` and `e ∈ C(b)`, then
`e ∈ C(c)` and `deg f_{x,be,ce} = D`. -/
theorem mem_cone_of_top {D : ℕ} (hD : hb.IsBound D) {x b c : W}
    (h : Top (hb.structConst x b c) D) : ∀ (ω : List B), cs.IsReduced ω →
      cs.wordProd ω ∈ cone cs b →
      cs.wordProd ω ∈ cone cs c ∧
        Top (hb.structConst x (b * cs.wordProd ω) (c * cs.wordProd ω)) D := by
  intro ω
  induction ω using List.reverseRecOn with
  | nil =>
    intro _ _
    rw [cs.wordProd_nil, mul_one, mul_one]
    exact ⟨one_mem_cone cs c, h⟩
  | append_singleton ω s ih =>
    intro hω hmem
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have hlen1 : cs.length (cs.wordProd (ω ++ [s])) = (ω ++ [s]).length := hω
    have hlen2 : cs.length (cs.wordProd ω) = ω.length := hω'
    have hprod : cs.wordProd (ω ++ [s]) = cs.wordProd ω * cs.simple s := by
      rw [cs.wordProd_append, cs.wordProd_singleton]
    have hasc : ¬cs.IsRightDescent (cs.wordProd ω) s := by
      rw [cs.not_isRightDescent_iff, ← hprod, hlen1, hlen2]
      simp
    rw [hprod] at hmem ⊢
    have hmem' := mem_cone_of_mul_simple_mem cs hasc hmem
    obtain ⟨hc', htop'⟩ := ih hω' hmem'
    have hb1 : ¬cs.IsRightDescent (b * cs.wordProd ω) s :=
      (mul_simple_mem_cone_iff cs hmem' hasc).mp hmem
    have hc1 : ¬cs.IsRightDescent (c * cs.wordProd ω) s := fun hd =>
      hb1 ((hb.isRightDescent_iff_of_top hD htop' s).mpr hd)
    refine ⟨(mul_simple_mem_cone_iff cs hc' hasc).mpr hc1, ?_⟩
    rw [← mul_assoc, ← mul_assoc]
    exact hb.top_mul_simple hD htop' hb1 hc1

/-- **Lemma 4.1.** If `deg f_{x,b,c} = D`, the maximum, then `C(b) = C(c)`. -/
theorem cone_eq_of_top {D : ℕ} (hD : hb.IsBound D) {x b c : W}
    (h : Top (hb.structConst x b c) D) : cone cs b = cone cs c := by
  have h' : Top (hb.structConst x⁻¹ c b) D := by rwa [← hb.structConst_symm' x b c]
  ext e
  constructor
  · intro he
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced e
    exact (hb.mem_cone_of_top hD h ω hω he).1
  · intro he
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced e
    exact (hb.mem_cone_of_top hD h' ω hω he).1

/-! ### Lemma 4.2 -/

/-- The hypothesis (4.1) of Lemma 4.2: `x = h k` is reduced and
`deg f_{k,b,d} + deg f_{h,d,c} = D`. -/
def Cut (D : ℕ) (h k b d c : W) : Prop :=
  cs.length (h * k) = cs.length h + cs.length k ∧
    ∃ n₁ n₂ : ℤ, Top (hb.structConst k b d) n₁ ∧ Top (hb.structConst h d c) n₂ ∧ n₁ + n₂ = D

variable {hb}

theorem Cut.top {D : ℕ} (hD : hb.IsBound D) {h k b d c : W} (hc : hb.Cut D h k b d c) :
    Top (hb.structConst (h * k) b c) D := by
  obtain ⟨hlen, n₁, n₂, h1, h2, hsum⟩ := hc
  exact (hb.degree_add_le_of_top hD hlen h1 h2).2 hsum

/-- Lemma 4.2: `s` cannot be a right ascent of `b` and a right descent of `d`. -/
theorem Cut.not_isRightDescent_mid {D : ℕ} (hD : hb.IsBound D) {h k b d c : W}
    (hc : hb.Cut D h k b d c) {s : B} (hbs : ¬cs.IsRightDescent b s) :
    ¬cs.IsRightDescent d s := by
  classical
  obtain ⟨hlen, n₁, n₂, h1, h2, hsum⟩ := hc
  intro hds
  have hexp := hb.structConst_mul_simple k d hbs
  rw [ite_eq_left hds] at hexp
  obtain ⟨m, hm, htop⟩ := ((L.monicDeg_xi s).top.mul h1).exists_top_add'
    (hb.posLead_structConst k b (d * cs.simple s))
  rw [← hexp] at htop
  have hle := (hb.degree_add_le_of_top hD hlen htop h2).1
  have hpos : (0 : ℤ) < (L (cs.simple s) : ℤ) := by exact_mod_cast L.simple_pos s
  omega

/-- Lemma 4.2: `s` cannot be a right descent of `b` and `c` and a right ascent of `d`. -/
theorem Cut.isRightDescent_mid {D : ℕ} (hD : hb.IsBound D) {h k b d c : W}
    (hc : hb.Cut D h k b d c) {s : B} (hbs : cs.IsRightDescent b s)
    (hcs : cs.IsRightDescent c s) : cs.IsRightDescent d s := by
  classical
  obtain ⟨hlen, n₁, n₂, h1, h2, hsum⟩ := hc
  by_contra hds
  -- `f_{k,b,d} = f_{k,bs,ds}`
  have hbs' : ¬cs.IsRightDescent (b * cs.simple s) s := by
    rw [← cs.isRightDescent_iff_not_isRightDescent_mul]
    exact hbs
  have hexp1 := hb.structConst_mul_simple k d hbs'
  rw [ite_eq_right hds, add_zero, mul_assoc, cs.simple_mul_simple_self, mul_one] at hexp1
  rw [hexp1] at h1
  -- `f_{h,ds,c} = f_{h,d,cs} + ξ_s f_{h,d,c}`
  have hexp2 := hb.structConst_mul_simple h c hds
  rw [ite_eq_left hcs] at hexp2
  obtain ⟨m, hm, htop⟩ := ((L.monicDeg_xi s).top.mul h2).exists_top_add'
    (hb.posLead_structConst h d (c * cs.simple s))
  rw [← hexp2] at htop
  have hle := (hb.degree_add_le_of_top hD hlen h1 htop).1
  have hpos : (0 : ℤ) < (L (cs.simple s) : ℤ) := by exact_mod_cast L.simple_pos s
  omega

/-- Lemma 4.2: the hypothesis (4.1) is preserved by a common right ascent of `b`, `d`, `c`. -/
theorem Cut.mul_simple {D : ℕ} (hD : hb.IsBound D) {h k b d c : W}
    (hc : hb.Cut D h k b d c) {s : B} (hbs : ¬cs.IsRightDescent b s)
    (hds : ¬cs.IsRightDescent d s) (hcs : ¬cs.IsRightDescent c s) :
    hb.Cut D h k (b * cs.simple s) (d * cs.simple s) (c * cs.simple s) := by
  classical
  obtain ⟨hlen, n₁, n₂, h1, h2, hsum⟩ := hc
  have hdesc : ∀ z : W, ¬cs.IsRightDescent z s → cs.IsRightDescent (z * cs.simple s) s := by
    intro z hz
    rw [cs.isRightDescent_iff_not_isRightDescent_mul, mul_assoc, cs.simple_mul_simple_self,
      mul_one]
    exact hz
  have hexp1 := hb.structConst_mul_simple k (d * cs.simple s) hbs
  rw [ite_eq_left (hdesc d hds), mul_assoc, cs.simple_mul_simple_self, mul_one] at hexp1
  have hexp2 := hb.structConst_mul_simple h (c * cs.simple s) hds
  rw [ite_eq_left (hdesc c hcs), mul_assoc, cs.simple_mul_simple_self, mul_one] at hexp2
  obtain ⟨m₁, hm₁, htop₁⟩ := h1.exists_top_add
    ((L.posLead_xi s).mul (hb.posLead_structConst k b (d * cs.simple s)))
  obtain ⟨m₂, hm₂, htop₂⟩ := h2.exists_top_add
    ((L.posLead_xi s).mul (hb.posLead_structConst h d (c * cs.simple s)))
  rw [← hexp1] at htop₁
  rw [← hexp2] at htop₂
  have hle := (hb.degree_add_le_of_top hD hlen htop₁ htop₂).1
  exact ⟨hlen, m₁, m₂, htop₁, htop₂, by omega⟩

/-- Lemma 4.2, along an accepted continuation `e` of `b` and `c`: the cut is preserved, and `e`
is accepted by `d` iff it is accepted by `b`. -/
theorem Cut.along {D : ℕ} (hD : hb.IsBound D) {h k b d c : W} (hc : hb.Cut D h k b d c) :
    ∀ (ω : List B), cs.IsReduced ω →
      (cs.wordProd ω ∈ cone cs b ↔ cs.wordProd ω ∈ cone cs d) ∧
        (cs.wordProd ω ∈ cone cs b →
          hb.Cut D h k (b * cs.wordProd ω) (d * cs.wordProd ω) (c * cs.wordProd ω)) := by
  have hbc : cone cs b = cone cs c := hb.cone_eq_of_top hD (hc.top hD)
  intro ω
  induction ω using List.reverseRecOn with
  | nil =>
    intro _
    rw [cs.wordProd_nil, mul_one, mul_one, mul_one]
    exact ⟨⟨fun _ => one_mem_cone cs d, fun _ => one_mem_cone cs b⟩, fun _ => hc⟩
  | append_singleton ω s ih =>
    intro hω
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have hlen1 : cs.length (cs.wordProd (ω ++ [s])) = (ω ++ [s]).length := hω
    have hlen2 : cs.length (cs.wordProd ω) = ω.length := hω'
    have hprod : cs.wordProd (ω ++ [s]) = cs.wordProd ω * cs.simple s := by
      rw [cs.wordProd_append, cs.wordProd_singleton]
    have hasc : ¬cs.IsRightDescent (cs.wordProd ω) s := by
      rw [cs.not_isRightDescent_iff, ← hprod, hlen1, hlen2]
      simp
    obtain ⟨hiff, hcut⟩ := ih hω'
    rw [hprod]
    -- with `e' = π(ω)` accepted by `b`, `d`, `c`: compare the ascents of `b e'`, `d e'`, `c e'`
    have key : cs.wordProd ω ∈ cone cs b →
        (cs.wordProd ω * cs.simple s ∈ cone cs b ↔ cs.wordProd ω * cs.simple s ∈ cone cs d) ∧
        (cs.wordProd ω * cs.simple s ∈ cone cs b →
          hb.Cut D h k (b * (cs.wordProd ω * cs.simple s)) (d * (cs.wordProd ω * cs.simple s))
            (c * (cs.wordProd ω * cs.simple s))) := by
      intro hb'
      have hd' := hiff.mp hb'
      have hc' : cs.wordProd ω ∈ cone cs c := hbc ▸ hb'
      have hcut' := hcut hb'
      have hbe := mul_simple_mem_cone_iff cs hb' hasc
      have hde := mul_simple_mem_cone_iff cs hd' hasc
      have hce := mul_simple_mem_cone_iff cs hc' hasc
      have hbc' : cs.wordProd ω * cs.simple s ∈ cone cs b ↔
          cs.wordProd ω * cs.simple s ∈ cone cs c := by rw [hbc]
      refine ⟨⟨fun hmem => ?_, fun hmem => ?_⟩, fun hmem => ?_⟩
      · exact hde.mpr (hcut'.not_isRightDescent_mid hD (hbe.mp hmem))
      · rw [hbe]
        intro hbd
        have hcd : cs.IsRightDescent (c * cs.wordProd ω) s := by
          by_contra hcn
          exact (hbe.mp (hbc'.mpr (hce.mpr hcn))) hbd
        exact (hde.mp hmem) (hcut'.isRightDescent_mid hD hbd hcd)
      · have h1 := hbe.mp hmem
        have h2 := hcut'.not_isRightDescent_mid hD h1
        have h3 := hce.mp (hbc'.mp hmem)
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
        exact hcut'.mul_simple hD h1 h2 h3
    refine ⟨⟨fun hmem => ?_, fun hmem => ?_⟩, fun hmem => ?_⟩
    · exact (key (mem_cone_of_mul_simple_mem cs hasc hmem)).1.mp hmem
    · have hd' := mem_cone_of_mul_simple_mem cs hasc hmem
      exact (key (hiff.mpr hd')).1.mpr hmem
    · exact (key (mem_cone_of_mul_simple_mem cs hasc hmem)).2 hmem

/-- **Lemma 4.2.** If `x = h k` is reduced and `deg f_{k,b,d} + deg f_{h,d,c} = D`, then
`C(b) = C(d) = C(c)`. -/
theorem Cut.cone_eq {D : ℕ} (hD : hb.IsBound D) {h k b d c : W} (hc : hb.Cut D h k b d c) :
    cone cs b = cone cs d ∧ cone cs b = cone cs c := by
  refine ⟨?_, hb.cone_eq_of_top hD (hc.top hD)⟩
  ext e
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced e
  exact (hc.along hD ω hω).1

end HeckeBasis

end LusztigBound
