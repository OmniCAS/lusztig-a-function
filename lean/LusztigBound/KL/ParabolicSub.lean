/-
Standard parabolic subgroups and Lusztig's deduction 14.12
(G. Lusztig, *Hecke algebras with unequal parameters*, 9.9, Lemma 9.10(d), 14.12).

A standard parabolic subgroup is given as in `KLData.P12`: a second Coxeter system `(W', S')`
with an injective homomorphism `ι : W' → W` which maps `S'` into `S`, and the weight function
`L' = L ∘ ι` (`IsParabolicSub`).

* `IsParabolicSub.length_map`: `ℓ(ι(y)) = ℓ'(y)` (a reduced word of an element of `W_I` has its
  letters in `I`).
* `HeckeBasis.emb`: the linear map `H' → H` with `T_y ↦ T_{ι(y)}`. It is multiplicative
  (`emb_mul`), commutes with the bar involutions (`emb_bar`) and maps `c'_y` to `c_{ι(y)}`
  (`emb_kl`; Lusztig 9.10(d)).
* `klStructConst_map`: `h_{ι(x),ι(y),ι(z)} = h'_{x,y,z}`, and `h_{ι(x),ι(y),w} = 0` for `w`
  outside `ι(W')`.
* `KLData.P12_of_P3_P4_P8`: P3, P4, P8 for `W` and P4, P8 for the parabolic subgroups imply P12
  (Lusztig 14.12).
-/
import LusztigBound.KL.Deductions

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]
  {B' : Type u} {W' : Type v} [Group W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'}
  {L' : WeightFunction cs'} {H' : Type w} [Ring H'] [Algebra ℤ[T;T⁻¹] H']

/-- `(W', S', L')` is a standard parabolic subsystem of `(W, S, L)`: `ι : W' → W` is an injective
homomorphism which maps the simple reflection `s'_i` to `s_{f(i)}`, and `L' = L ∘ ι`. Then `ι`
identifies `(W', S')` with `(W_I, I)` for `I = {s_{f(i)}}`. -/
structure IsParabolicSub (cs' : CoxeterSystem M' W') (L' : WeightFunction cs')
    (cs : CoxeterSystem M W) (L : WeightFunction cs) (f : B' → B) (ι : W' →* W) : Prop where
  injective : Function.Injective ι
  map_simple : ∀ i : B', ι (cs'.simple i) = cs.simple (f i)
  weight : ∀ y : W', L' y = L (ι y)

/-- A list whose members are values of `f` is the image of a list under `f`. -/
theorem exists_map_eq_of_forall_mem_range {α β : Type*} (f : α → β) :
    ∀ l : List β, (∀ b ∈ l, b ∈ Set.range f) → ∃ l' : List α, l'.map f = l
  | [], _ => ⟨[], rfl⟩
  | b :: l, h => by
    obtain ⟨a, ha⟩ := h b (by simp)
    obtain ⟨l', hl'⟩ := exists_map_eq_of_forall_mem_range f l fun b' hb' => h b' (by simp [hb'])
    exact ⟨a :: l', by rw [List.map_cons, ha, hl']⟩

namespace IsParabolicSub

variable {f : B' → B} {ι : W' →* W} (hι : IsParabolicSub cs' L' cs L f ι)

include hι

theorem map_wordProd (ω : List B') : ι (cs'.wordProd ω) = cs.wordProd (ω.map f) := by
  induction ω with
  | nil => rw [cs'.wordProd_nil, map_one, List.map_nil, cs.wordProd_nil]
  | cons i ω ih =>
    rw [cs'.wordProd_cons, map_mul, hι.map_simple, ih, List.map_cons, cs.wordProd_cons]

theorem mem_parabolic (y : W') : ι y ∈ parabolic cs (Set.range f) := by
  obtain ⟨ω, -, rfl⟩ := cs'.exists_isReduced y
  rw [hι.map_wordProd]
  refine wordProd_mem_parabolic cs _ fun s hs => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨i, rfl⟩

/-- `ι` preserves the length. -/
theorem length_map (y : W') : cs.length (ι y) = cs'.length y := by
  apply le_antisymm
  · obtain ⟨ω, hω, rfl⟩ := cs'.exists_isReduced y
    rw [hι.map_wordProd]
    have h1 := cs.length_wordProd_le (ω.map f)
    rw [List.length_map] at h1
    have h2 : cs'.length (cs'.wordProd ω) = ω.length := hω
    omega
  · obtain ⟨ω, hω, hy⟩ := cs.exists_isReduced (ι y)
    have hmem : cs.wordProd ω ∈ parabolic cs (Set.range f) := by
      rw [← hy]
      exact hι.mem_parabolic y
    obtain ⟨ω', rfl⟩ := exists_map_eq_of_forall_mem_range f ω
      (mem_of_mem_reduced_word cs ω hω hmem)
    have h2 : cs.length (cs.wordProd (ω'.map f)) = (ω'.map f).length := hω
    rw [List.length_map] at h2
    have hy' : y = cs'.wordProd ω' := hι.injective (by rw [hy, hι.map_wordProd])
    rw [hy, h2, hy']
    exact cs'.length_wordProd_le ω'

theorem isLeftDescent_iff (y : W') (i : B') :
    cs.IsLeftDescent (ι y) (f i) ↔ cs'.IsLeftDescent y i := by
  unfold CoxeterSystem.IsLeftDescent
  rw [← hι.map_simple, ← map_mul, hι.length_map, hι.length_map]

theorem xi_eq (i : B') : L'.xi i = L.xi (f i) := by
  unfold WeightFunction.xi
  rw [hι.weight, hι.map_simple]

end IsParabolicSub

namespace HeckeBasis

variable (hb' : HeckeBasis cs' L' H') (hb : HeckeBasis cs L H)

/-! ### The embedding `H' → H` -/

/-- The linear map `H' → H` with `T_y ↦ T_{ι(y)}` (Lusztig 9.9). -/
noncomputable def emb (ι : W' →* W) : H' →ₗ[ℤ[T;T⁻¹]] H :=
  hb'.basis.constr ℤ[T;T⁻¹] fun y => hb.basis (ι y)

theorem emb_basis (ι : W' →* W) (y : W') : hb'.emb hb ι (hb'.basis y) = hb.basis (ι y) :=
  hb'.basis.constr_basis _ _ y

theorem emb_one (ι : W' →* W) : hb'.emb hb ι 1 = 1 := by
  rw [← hb'.basis_one, hb'.emb_basis, map_one, hb.basis_one]

/-- The coefficient of `T_{ι(y)}` in the image of `X` is the coefficient of `T_y` in `X`. -/
theorem repr_emb {ι : W' →* W} (hinj : Function.Injective ι) (X : H') (y : W') :
    hb.basis.repr (hb'.emb hb ι X) (ι y) = hb'.basis.repr X y := by
  classical
  refine hb'.basis_induction
    (p := fun X => hb.basis.repr (hb'.emb hb ι X) (ι y) = hb'.basis.repr X y) ?_ ?_ ?_ ?_ X
  · intro z
    rw [hb'.emb_basis, hb.basis.repr_self, hb'.basis.repr_self, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : z = y
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have h' : ι z ≠ ι y := fun e => h (hinj e)
      rw [ite_eq_right h, ite_eq_right h']
  · simp
  · intro a b ha hb''
    simp only [map_add, Finsupp.add_apply, ha, hb'']
  · intro a x hx
    simp only [map_smul, Finsupp.smul_apply, hx]

/-- The image of `X` has no coefficient outside `ι(W')`. -/
theorem repr_emb_of_notMem_range (ι : W' →* W) (X : H') {w : W} (hw : w ∉ Set.range ι) :
    hb.basis.repr (hb'.emb hb ι X) w = 0 := by
  classical
  refine hb'.basis_induction (p := fun X => hb.basis.repr (hb'.emb hb ι X) w = 0) ?_ ?_ ?_ ?_ X
  · intro z
    rw [hb'.emb_basis, hb.basis.repr_self, Finsupp.single_apply, ite_eq_right]
    exact fun h => hw ⟨z, h⟩
  · simp
  · intro a b ha hb''
    rw [map_add, map_add, Finsupp.add_apply, ha, hb'', add_zero]
  · intro a x hx
    rw [map_smul, map_smul, Finsupp.smul_apply, hx, smul_zero]

variable {hb' hb} {f : B' → B} {ι : W' →* W} (hι : IsParabolicSub cs' L' cs L f ι)

include hι

theorem emb_simple_mul_basis (i : B') (y : W') :
    hb'.emb hb ι (hb'.basis (cs'.simple i) * hb'.basis y) =
      hb.basis (cs.simple (f i)) * hb.basis (ι y) := by
  classical
  rw [hb'.simple_mul_basis y i, hb.simple_mul_basis (ι y) (f i), map_add, hb'.emb_basis, map_mul,
    hι.map_simple]
  congr 1
  by_cases hd : cs'.IsLeftDescent y i
  · rw [ite_eq_left hd, ite_eq_left ((hι.isLeftDescent_iff y i).mpr hd), map_smul, hb'.emb_basis,
      hι.xi_eq]
  · rw [ite_eq_right hd, ite_eq_right (fun h => hd ((hι.isLeftDescent_iff y i).mp h)), map_zero]

theorem emb_simple_mul (i : B') (X : H') :
    hb'.emb hb ι (hb'.basis (cs'.simple i) * X) =
      hb.basis (cs.simple (f i)) * hb'.emb hb ι X := by
  refine hb'.basis_induction (p := fun X => hb'.emb hb ι (hb'.basis (cs'.simple i) * X) =
    hb.basis (cs.simple (f i)) * hb'.emb hb ι X) ?_ ?_ ?_ ?_ X
  · intro y
    rw [emb_simple_mul_basis hι, hb'.emb_basis]
  · simp
  · intro a b ha hb''
    rw [mul_add, map_add, map_add, mul_add, ha, hb'']
  · intro a x hx
    rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hx]

theorem emb_basis_mul : ∀ (n : ℕ) (x : W'), cs'.length x = n → ∀ X : H',
    hb'.emb hb ι (hb'.basis x * X) = hb.basis (ι x) * hb'.emb hb ι X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx X
  by_cases h1 : x = 1
  · subst h1
    rw [hb'.basis_one, one_mul, map_one, hb.basis_one, one_mul]
  obtain ⟨i, hi⟩ := cs'.exists_leftDescent_of_ne_one h1
  have hlt : cs'.length (cs'.simple i * x) < n := by
    have := cs'.isLeftDescent_iff.mp hi
    omega
  have hx' : ι x = cs.simple (f i) * ι (cs'.simple i * x) := by
    rw [map_mul, hι.map_simple, cs.simple_mul_simple_cancel_left]
  have hT : hb.basis (ι x) =
      hb.basis (cs.simple (f i)) * hb.basis (ι (cs'.simple i * x)) := by
    rw [hb.simple_mul_basis_of_not_isLeftDescent (fun h =>
      HeckeBasis.not_isLeftDescent_simple_mul hi ((hι.isLeftDescent_iff _ i).mp h)), ← hx']
  rw [hb'.basis_eq_simple_mul hi, mul_assoc, emb_simple_mul hι, ih _ hlt _ rfl, hT, mul_assoc]

/-- The embedding is multiplicative. -/
theorem emb_mul (X Y : H') : hb'.emb hb ι (X * Y) = hb'.emb hb ι X * hb'.emb hb ι Y := by
  refine hb'.basis_induction
    (p := fun X => hb'.emb hb ι (X * Y) = hb'.emb hb ι X * hb'.emb hb ι Y) ?_ ?_ ?_ ?_ X
  · intro x
    rw [emb_basis_mul hι _ x rfl, hb'.emb_basis]
  · simp
  · intro a b ha hb''
    rw [add_mul, map_add, map_add, add_mul, ha, hb'']
  · intro a x hx
    rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

theorem emb_binv (u : W') : hb'.emb hb ι (hb'.binv u) = hb.binv (ι u) := by
  refine hb.eq_binv_of_mul_eq_one ?_
  rw [← hb'.emb_basis hb ι, ← emb_mul hι, hb'.binv_mul, hb'.emb_one]

/-- The embedding commutes with the bar involutions. -/
theorem emb_bar (X : H') : hb'.emb hb ι (hb'.bar X) = hb.bar (hb'.emb hb ι X) := by
  refine hb'.basis_induction
    (p := fun X => hb'.emb hb ι (hb'.bar X) = hb.bar (hb'.emb hb ι X)) ?_ ?_ ?_ ?_ X
  · intro y
    rw [hb'.bar_basis, emb_binv hι, hb'.emb_basis, hb.bar_basis, map_inv]
  · simp
  · intro a b ha hb''
    rw [map_add, map_add, map_add, map_add, ha, hb'']
  · intro a x hx
    rw [hb'.bar_smul, map_smul, map_smul, hb.bar_smul, hx]

/-- **Lusztig, Lemma 9.10(d).** The embedding maps `c'_y` to `c_{ι(y)}`. -/
theorem emb_kl (y : W') : hb'.emb hb ι (hb'.kl y) = hb.kl (ι y) := by
  classical
  have hδ := hb.eq_zero_of_bar_eq_of_isNegative
    (δ := hb'.emb hb ι (hb'.kl y) - hb.kl (ι y))
    (by rw [map_sub, ← emb_bar hι, hb'.bar_kl, hb.bar_kl]) (fun w => by
      have e : hb'.emb hb ι (hb'.kl y) - hb.kl (ι y) =
          hb'.emb hb ι (hb'.kl y - hb'.basis y) - (hb.kl (ι y) - hb.basis (ι y)) := by
        rw [map_sub, hb'.emb_basis]
        abel
      rw [e, map_sub, Finsupp.sub_apply]
      refine IsNegative.sub ?_ (hb.isNegative_repr_kl_sub (ι y) w)
      by_cases hw : w ∈ Set.range ι
      · obtain ⟨z, rfl⟩ := hw
        rw [hb'.repr_emb hb hι.injective]
        exact hb'.isNegative_repr_kl_sub y z
      · rw [hb'.repr_emb_of_notMem_range hb ι _ hw]
        exact isNegative_zero)
  exact sub_eq_zero.mp hδ

/-- The coordinates of `c_{ι(x)} c_{ι(y)}` in the Kazhdan–Lusztig basis of `H` are those of
`c'_x c'_y` in the Kazhdan–Lusztig basis of `H'`, transported by `ι`. -/
theorem klBasis_repr_kl_mul_kl (x y : W') :
    hb.klBasis.repr (hb.kl (ι x) * hb.kl (ι y)) =
      Finsupp.mapDomain ι (hb'.klBasis.repr (hb'.kl x * hb'.kl y)) := by
  have hfun : (⇑(hb'.emb hb ι) ∘ hb'.kl) = hb.kl ∘ ι := funext fun z => emb_kl hι z
  have h : hb.kl (ι x) * hb.kl (ι y) = Finsupp.linearCombination ℤ[T;T⁻¹] hb.kl
      (Finsupp.mapDomain ι (hb'.klBasis.repr (hb'.kl x * hb'.kl y))) := by
    rw [Finsupp.linearCombination_mapDomain, ← hfun, ← Finsupp.apply_linearCombination,
      hb'.linearCombination_kl_repr, emb_mul hι, emb_kl hι, emb_kl hι]
  rw [h, hb.klBasis_repr_linearCombination]

/-- `h_{ι(x),ι(y),ι(z)} = h'_{x,y,z}`. -/
theorem klStructConst_map (x y z : W') :
    hb.klStructConst (ι x) (ι y) (ι z) = hb'.klStructConst x y z := by
  unfold klStructConst
  rw [klBasis_repr_kl_mul_kl (hb' := hb') hι, Finsupp.mapDomain_apply_of_injective hι.injective]

/-- `h_{ι(x),ι(y),w} = 0` for `w` outside `ι(W')`. -/
theorem klStructConst_eq_zero_of_notMem_range (hb' : HeckeBasis cs' L' H') (x y : W') {w : W}
    (hw : w ∉ Set.range ι) : hb.klStructConst (ι x) (ι y) w = 0 := by
  unfold klStructConst
  rw [klBasis_repr_kl_mul_kl (hb' := hb') hι, Finsupp.mapDomain_of_notMem_range _ _ hw]

end HeckeBasis

namespace KLData

variable {hb : HeckeBasis cs L H} {hb' : HeckeBasis cs' L' H'} (D : KLData hb) (D' : KLData hb')
  {f : B' → B} {ι : W' →* W} (hι : IsParabolicSub cs' L' cs L f ι)

include hι

theorem h_map (x y z : W') : D.h (ι x) (ι y) (ι z) = D'.h x y z := by
  rw [D.h_apply, D'.h_apply, HeckeBasis.klStructConst_map (hb' := hb') hι]

/-- The **a**-function of the parabolic subgroup is at most that of `W`. -/
theorem a_le_a_map (z : W') : D'.a z ≤ D.a (ι z) := by
  obtain ⟨x, y, hxy⟩ := D'.a_attained z
  rw [← KLData.h_map D D' hι] at hxy
  exact_mod_cast D.a_bound _ _ _ _ hxy

/-- **Lusztig 14.12** for one parabolic subgroup. Assume P3, P4, P8 for `W` and P4, P8 for
`W'`. Then `a'(y) = a(ι(y))` for `y ∈ W'`.

Let `d ∈ 𝒟` with `γ_{y⁻¹,y,d} ≠ 0` (P3). Since `c_{y⁻¹} c_y` lies in the image of `H'`, we have
`d⁻¹ = ι(e)` and `v^{a(d⁻¹)}` occurs in `h'_{y⁻¹,y,e}`; so `a'(e) = a(ι(e))` and
`γ'_{y⁻¹,y,e⁻¹} ≠ 0`. By P8, `y ∼_L e` in `W'` and `ι(y) ∼_L ι(e)` in `W`; by P4, `a'(y) = a'(e)`
and `a(ι(y)) = a(ι(e))`. -/
theorem a_map_eq (h3 : D.P3) (h4 : D.P4) (h8 : D.P8) (h4' : D'.P4) (h8' : D'.P8) (y : W') :
    D'.a y = D.a (ι y) := by
  obtain ⟨d, ⟨-, hγ⟩, -⟩ := h3 (ι y)
  have hh : (D.h (ι y⁻¹) (ι y) d⁻¹).coeff (D.a d⁻¹ : ℤ) ≠ 0 := by
    have e : ι y⁻¹ = (ι y)⁻¹ := map_inv ι y
    rw [e]
    exact hγ
  have hne : D.h (ι y⁻¹) (ι y) d⁻¹ ≠ 0 := by
    intro h0
    rw [h0] at hh
    simp at hh
  obtain ⟨e, he⟩ : d⁻¹ ∈ Set.range ι := by
    by_contra hnot
    apply hne
    rw [D.h_apply]
    exact HeckeBasis.klStructConst_eq_zero_of_notMem_range hι hb' y⁻¹ y hnot
  rw [← he, KLData.h_map D D' hι] at hh
  have h1 : D.a (ι e) ≤ D'.a e := by exact_mod_cast D'.a_bound _ _ _ _ hh
  have hae : D'.a e = D.a (ι e) := le_antisymm (KLData.a_le_a_map D D' hι e) h1
  have hγ' : D'.gamma y⁻¹ y e⁻¹ ≠ 0 := by
    unfold KLData.gamma
    rw [inv_inv, hae]
    exact hh
  have k' := (h8' y⁻¹ y e⁻¹ hγ').2.1
  rw [inv_inv] at k'
  have k := (h8 (ι y)⁻¹ (ι y) d hγ).2.1
  rw [← he] at k
  have ha' : D'.a y = D'.a e :=
    le_antisymm (h4' y e (D'.leLR_of_leL k'.2)) (h4' e y (D'.leLR_of_leL k'.1))
  have ha : D.a (ι y) = D.a (ι e) :=
    le_antisymm (h4 _ _ (D.leLR_of_leL k.2)) (h4 _ _ (D.leLR_of_leL k.1))
  rw [ha', hae, ha]

omit hι in
/-- **Lusztig 14.12**: P3, P4 and P8, for `W` and for its standard parabolic subgroups, imply
P12. -/
theorem P12_of_P3_P4_P8 (h3 : D.P3) (h4 : D.P4) (h8 : D.P8)
    (hpar : ∀ (B' : Type u) (W' : Type v) [Group W'] (M' : CoxeterMatrix B')
      (cs' : CoxeterSystem M' W') (L' : WeightFunction cs') (H' : Type w) [Ring H']
      [Algebra ℤ[T;T⁻¹] H'] (hb' : HeckeBasis cs' L' H')
      (D' : KLData hb') (f : B' → B) (ι : W' →* W), Function.Injective ι →
      (∀ i : B', ι (cs'.simple i) = cs.simple (f i)) → (∀ y : W', L' y = L (ι y)) →
        D'.P3 ∧ D'.P4 ∧ D'.P8) : D.P12 := by
  intro B' W' _ M' cs' L' H' _ _ hb' D' f ι hinj hsimple hweight y
  obtain ⟨-, h4', h8'⟩ := hpar B' W' M' cs' L' H' hb' D' f ι hinj hsimple hweight
  exact KLData.a_map_eq D D' ⟨hinj, hsimple, hweight⟩ h3 h4 h8 h4' h8' y

end KLData

end LusztigBound
