/-
Standard parabolic subgroups are Coxeter systems (Bourbaki, *Groupes et algèbres de Lie* IV §1.8,
Théorème 2), and the structure constants of their Hecke algebras are those of `W`.

* `parabolicSystem cs K`: the Coxeter system on `W_K = parabolic cs K` with the restricted
  Coxeter matrix `restrictMatrix M K` and the simple reflections `s_k`, `k ∈ K`.
  The map `incl : W(M|_K) → W`, `s_k ↦ s_k`, is injective: the geometric representation of
  `W(M|_K)` is the restriction of that of `W` to the span of the `α_k` (`rho_incl_embV`), and
  both are faithful. Its image is `W_K`.
* `length_coe`: lengths in `W_K` and in `W` agree.
* `parabolicWeight L`: the restriction of `L` to `W_K`; `isParabolicSub`: `W_K ⊆ W` is a standard
  parabolic subsystem in the sense of `IsParabolicSub`.
* `structConst_coe`, `structConst_eq_zero_of_notMem`: for `a, b ∈ W_K`, the structure constants
  `f_{a,b,c}` of `H` are those of any Hecke algebra of `W_K`, and vanish for `c ∉ W_K`.
-/
import LusztigBound.Defs.Parabolic
import LusztigBound.KL.ParabolicSub
import LusztigBound.Reduction.HeckeExistence

namespace LusztigBound

open scoped LaurentPolynomial

open CoxeterSystem

universe u v w

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### The geometric representation of `W(M|_K)` inside that of `W` -/

/-- The embedding `ℝ^{(K)} → ℝ^{(B)}` of the span of the simple roots `α_k`, `k ∈ K`. -/
noncomputable def embV (K : Set B) : (K →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ Subtype.val

theorem embV_apply (K : Set B) (v : K →₀ ℝ) : embV K v = Finsupp.mapDomain Subtype.val v :=
  rfl

theorem embV_simpleRoot (K : Set B) (k : K) : embV K (simpleRoot k) = simpleRoot (k : B) := by
  rw [embV_apply, simpleRoot, simpleRoot, Finsupp.mapDomain_single]

theorem embV_injective (K : Set B) : Function.Injective (embV K) :=
  Finsupp.mapDomain_injective Subtype.val_injective

theorem bil_embV (K : Set B) (k : K) (v : K →₀ ℝ) :
    bil M (simpleRoot (k : B)) (embV K v) = bil (restrictMatrix M K) (simpleRoot k) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single j a =>
    rw [embV_apply, Finsupp.mapDomain_single, simpleRoot, simpleRoot, bil_single_single,
      bil_single_single]
    rfl

/-- The homomorphism `W(M|_K) → W` with `s_k ↦ s_k`. -/
noncomputable def incl (K : Set B) : (restrictMatrix M K).Group →* W :=
  (restrictMatrix M K).toCoxeterSystem.lift
    ⟨fun k => cs.simple k, fun i j => cs.simple_mul_simple_pow i j⟩

theorem incl_simple (K : Set B) (k : K) :
    incl cs K ((restrictMatrix M K).toCoxeterSystem.simple k) = cs.simple k :=
  (restrictMatrix M K).toCoxeterSystem.lift_apply_simple _ k

/-- The geometric representation of `W(M|_K)` is the restriction of that of `W`. -/
theorem rho_incl_embV (K : Set B) (w' : (restrictMatrix M K).Group) (v : K →₀ ℝ) :
    rho cs (incl cs K w') (embV K v) =
      embV K (rho (restrictMatrix M K).toCoxeterSystem w' v) := by
  revert v
  refine (restrictMatrix M K).toCoxeterSystem.simple_induction
    (p := fun w' => ∀ v, rho cs (incl cs K w') (embV K v) =
      embV K (rho (restrictMatrix M K).toCoxeterSystem w' v)) w' (fun k v => ?_) (fun v => ?_)
    (fun a b ha hb v => ?_)
  · rw [incl_simple, rho_simple, rho_simple, refl_apply, refl_apply, map_sub, map_smul,
      embV_simpleRoot, bil_embV]
  · rw [map_one, map_one, map_one, Module.End.one_apply, Module.End.one_apply]
  · rw [map_mul, rho_mul, hb, ha, rho_mul]

theorem incl_injective (K : Set B) : Function.Injective (incl cs K) := by
  refine (injective_iff_map_eq_one _).mpr fun w' hw' => ?_
  apply rho_injective (restrictMatrix M K).toCoxeterSystem
  rw [map_one]
  refine LinearMap.ext fun v => ?_
  have h := rho_incl_embV cs K w' v
  rw [hw', map_one, Module.End.one_apply] at h
  rw [Module.End.one_apply]
  exact (embV_injective K h).symm

theorem range_incl (K : Set B) : (incl cs K).range = parabolic cs K := by
  rw [MonoidHom.range_eq_map, ← (restrictMatrix M K).toCoxeterSystem.subgroup_closure_range_simple,
    MonoidHom.map_closure]
  unfold parabolic
  congr 1
  rw [← Set.range_comp, Set.image_eq_range]
  congr 1
  funext k
  exact incl_simple cs K k

/-! ### The Coxeter system of `W_K` -/

/-- **Standard parabolic subgroups are Coxeter systems**: `W_K` with the restricted Coxeter matrix
and the simple reflections `s_k`, `k ∈ K`. -/
noncomputable def parabolicSystem (K : Set B) :
    CoxeterSystem (restrictMatrix M K) (parabolic cs K) :=
  ⟨((MonoidHom.ofInjective (incl_injective cs K)).trans
    (MulEquiv.subgroupCongr (range_incl cs K))).symm⟩

theorem parabolicSystem_simple (K : Set B) (k : K) :
    (((parabolicSystem cs K).simple k : parabolic cs K) : W) = cs.simple k :=
  incl_simple cs K k

variable {cs}

theorem coe_wordProd {K : Set B} (ω : List K) :
    (((parabolicSystem cs K).wordProd ω : parabolic cs K) : W) =
      cs.wordProd (ω.map Subtype.val) := by
  induction ω with
  | nil => rw [CoxeterSystem.wordProd_nil, List.map_nil, cs.wordProd_nil, Subgroup.coe_one]
  | cons k ω ih =>
    rw [CoxeterSystem.wordProd_cons, Subgroup.coe_mul, parabolicSystem_simple, ih, List.map_cons,
      cs.wordProd_cons]

/-- Lengths in `W_K` and in `W` agree. -/
theorem length_coe {K : Set B} (y : parabolic cs K) :
    cs.length (y : W) = (parabolicSystem cs K).length y := by
  apply le_antisymm
  · obtain ⟨ω, hω, rfl⟩ := (parabolicSystem cs K).exists_isReduced y
    rw [coe_wordProd]
    have h1 := cs.length_wordProd_le (ω.map Subtype.val)
    rw [List.length_map] at h1
    have h2 : (parabolicSystem cs K).length ((parabolicSystem cs K).wordProd ω) = ω.length := hω
    omega
  · obtain ⟨ω, hω, hy⟩ := cs.exists_isReduced (y : W)
    have hmem : cs.wordProd ω ∈ parabolic cs K := by rw [← hy]; exact y.2
    obtain ⟨ω', rfl⟩ := exists_map_eq_of_forall_mem_range Subtype.val ω fun b hb =>
      ⟨⟨b, mem_of_mem_reduced_word cs ω hω hmem b hb⟩, rfl⟩
    have h2 : cs.length (cs.wordProd (ω'.map Subtype.val)) = (ω'.map Subtype.val).length := hω
    rw [List.length_map] at h2
    have hy' : y = (parabolicSystem cs K).wordProd ω' :=
      Subtype.ext (by rw [hy, coe_wordProd])
    rw [hy, h2, hy']
    exact (parabolicSystem cs K).length_wordProd_le ω'

/-- The restriction of `L` to `W_K`. -/
noncomputable def parabolicWeight (L : WeightFunction cs) (K : Set B) :
    WeightFunction (parabolicSystem cs K) where
  toFun y := L (y : W)
  map_mul_of_length_add a b h := by
    rw [← length_coe, ← length_coe, ← length_coe, Subgroup.coe_mul] at h
    rw [Subgroup.coe_mul]
    exact L.map_mul_of_length_add _ _ h
  simple_pos k := by
    show 0 < L (((parabolicSystem cs K).simple k : parabolic cs K) : W)
    rw [parabolicSystem_simple]
    exact L.simple_pos k

theorem parabolicWeight_apply (L : WeightFunction cs) (K : Set B) (y : parabolic cs K) :
    parabolicWeight L K y = L (y : W) :=
  rfl

/-- `W_K ⊆ W` is a standard parabolic subsystem. -/
theorem isParabolicSub (L : WeightFunction cs) (K : Set B) :
    IsParabolicSub (parabolicSystem cs K) (parabolicWeight L K) cs L Subtype.val
      (parabolic cs K).subtype :=
  ⟨Subtype.val_injective, parabolicSystem_simple cs K, fun _ => rfl⟩

/-- The image of a standard parabolic subgroup of `W_K` is a standard parabolic subgroup of `W`. -/
theorem map_parabolic {K : Set B} (I : Set K) :
    (parabolic (parabolicSystem cs K) I).map (parabolic cs K).subtype =
      parabolic cs (Subtype.val '' I) := by
  unfold parabolic
  rw [MonoidHom.map_closure, Set.image_image, Set.image_image]
  congr 1
  ext w
  simp only [Set.mem_image, Subgroup.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (parabolicSystem_simple cs K x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, parabolicSystem_simple cs K x⟩

/-! ### Structure constants of `W_K` -/

variable {L : WeightFunction cs} {H : Type w} [Ring H] [Algebra ℤ[T;T⁻¹] H]

/-- For `a, b, c ∈ W_K`, `f_{a,b,c}` is the structure constant of any Hecke algebra of `W_K`. -/
theorem structConst_coe (hb : HeckeBasis cs L H) {K : Set B} {H' : Type*} [Ring H']
    [Algebra ℤ[T;T⁻¹] H'] (hb' : HeckeBasis (parabolicSystem cs K) (parabolicWeight L K) H')
    (a b c : parabolic cs K) :
    hb.structConst (a : W) (b : W) (c : W) = hb'.structConst a b c := by
  have hι := isParabolicSub L K
  unfold HeckeBasis.structConst
  have e : hb.basis (a : W) * hb.basis (b : W) =
      hb'.emb hb (parabolic cs K).subtype (hb'.basis a * hb'.basis b) := by
    rw [HeckeBasis.emb_mul hι, hb'.emb_basis, hb'.emb_basis]
    rfl
  rw [e]
  exact hb'.repr_emb hb hι.injective _ c

/-- For `a, b ∈ W_K` and `u ∉ W_K`, `f_{a,b,u} = 0`. -/
theorem structConst_eq_zero_of_notMem (hb : HeckeBasis cs L H) {K : Set B} {a b u : W}
    (ha : a ∈ parabolic cs K) (hb_ : b ∈ parabolic cs K) (hu : u ∉ parabolic cs K) :
    hb.structConst a b u = 0 := by
  obtain ⟨H', hR, hA, ⟨hb'⟩⟩ := exists_heckeBasis (parabolicSystem cs K) (parabolicWeight L K)
  have hι := isParabolicSub L K
  unfold HeckeBasis.structConst
  have e : hb.basis a * hb.basis b = hb'.emb hb (parabolic cs K).subtype
      (hb'.basis ⟨a, ha⟩ * hb'.basis ⟨b, hb_⟩) := by
    rw [HeckeBasis.emb_mul hι, hb'.emb_basis, hb'.emb_basis]
    rfl
  rw [e]
  refine hb'.repr_emb_of_notMem_range hb _ _ fun ⟨y, hy⟩ => hu ?_
  rw [← hy]
  exact y.2

end LusztigBound
