/-
The inductive step of the proof of Theorem 1.4 given in the main text (paper, §3): from an
intersecting set `𝔔_{n-1}` with the properties I, S, U to the set

  `𝔔_n = σ_n(𝔄) ∪ 𝔅 ∪ {H_n}`     (3.2).

The file follows §3.1–§3.4: the construction of `𝔄 = 𝔄₀ ⊔ 𝔄₁ ⊔ ⋯` and `𝔅`, Lemmas 3.3–3.10,
Lemmas 3.12–3.14, Proposition 3.11, and the properties C(n), I(n), S(n), U(n).

The situation is described by the structure `Step`: group elements `wa`, `wb`, `we`, `t`
standing for `x_1`, `x_n`, `e_{n-1}`, `σ_n`, a root `h` of `H_n`, and the set `𝔔' = 𝔔_{n-1}`.
Then `t * wb` is `x_n s_{i_n}` and `t * we` is `e_n`. The chambers enter through the points
`pt cs w ∈ wC` (see `Geometry/ChamberPath.lean`): "`H_γ` separates `uC` and `wC`" is
`pt cs u γ * pt cs w γ < 0`.
-/
import LusztigBound.Geometry.ChamberPath

namespace LusztigBound

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Pairs of hyperplanes meeting in `U°` -/

/-- `H_γ ∩ H_δ ∩ U° ≠ ∅`. -/
def Meet (γ δ : B →₀ ℝ) : Prop :=
  (hyperplane γ ∩ hyperplane δ ∩ titsConeInterior cs).Nonempty

theorem dualAct_injective (w : W) : Function.Injective (dualAct cs w) := by
  apply Function.LeftInverse.injective (g := dualAct cs w⁻¹)
  intro f
  apply LinearMap.ext
  intro v
  show f (rho cs w⁻¹ (rho cs w⁻¹⁻¹ v)) = f v
  rw [rho_rho_inv]

/-- An open half space is convex. -/
theorem convex_halfSpace (v : B →₀ ℝ) (p : ℝ) :
    Convex ℝ {g : Module.Dual ℝ (B →₀ ℝ) | g v * p < 0} := by
  intro g₁ h₁ g₂ h₂ a b ha hb hab
  have h₁' : g₁ v * p < 0 := h₁
  have h₂' : g₂ v * p < 0 := h₂
  show (a • g₁ + b • g₂) v * p < 0
  have e : (a • g₁ + b • g₂) v * p = a * (g₁ v * p) + b * (g₂ v * p) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [e]
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by rw [← ha0, zero_add] at hab; exact hab
    rw [← ha0, hb1]
    linarith
  · nlinarith [mul_neg_of_pos_of_neg ha0 h₁']

section

variable {cs}

theorem Meet.symm {γ δ : B →₀ ℝ} (h : Meet cs γ δ) : Meet cs δ γ := by
  obtain ⟨f, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨f, ⟨h2, h1⟩, h3⟩

theorem meet_neg_right_iff {γ δ : B →₀ ℝ} : Meet cs γ (-δ) ↔ Meet cs γ δ := by
  unfold Meet
  rw [hyperplane_neg]

/-- If `H_ζ` does not meet `H_γ` in `U°`, then all points of `H_γ ∩ U°` lie on the same side of
`H_ζ` (Lemma 2.10 for the convex set `H_γ ∩ U°`). -/
theorem mul_pos_of_not_meet [Finite B] {ζ γ : B →₀ ℝ} (hn : ¬Meet cs ζ γ)
    {f g : Module.Dual ℝ (B →₀ ℝ)} (hf : f ∈ hyperplane γ) (hfU : f ∈ titsConeInterior cs)
    (hg : g ∈ hyperplane γ) (hgU : g ∈ titsConeInterior cs) : 0 < f ζ * g ζ := by
  by_contra hcon
  apply hn
  obtain ⟨p, hp1, hp2, hp3⟩ := hyperplane_inter_nonempty_of_convex
    ((convex_hyperplane γ).inter (convex_titsConeInterior cs)) ζ ⟨hf, hfU⟩ ⟨hg, hgU⟩
    (not_lt.mp hcon)
  exact ⟨p, ⟨hp1, hp2⟩, hp3⟩

end

/-! ### The situation of the inductive step -/

/-- The situation of the inductive step in §3.1 of the paper, for the `n`-th deletion position:

* `wa = x_1`, `wb = x_n`, `we = e_{n-1}`, `t = σ_n`, `h` a root of `H_n`, `𝔔' = 𝔔_{n-1}`;
* `same` is Lemma 2.14, `sep` is Lemma 2.15, `unique` is Lemma 2.2(2);
* `inter` is I(n-1), `U` is U(n-1), and `S` is the consequence of S(n-1) stated in
  Lemma 3.3(3). -/
structure Step (wa wb we t : W) (h : B →₀ ℝ)
    (𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) : Prop where
  /-- `h` is a root with `H_n = H_h`. -/
  isRoot : IsRoot cs h
  /-- `t = σ_n` is the reflection in `H_n`. -/
  rho_t : rho cs t = refl M h
  /-- Lemma 2.14: `x_1 C` and `x_n C` lie on the same side of `H_n`. -/
  same : 0 < pt cs wa h * pt cs wb h
  /-- Lemma 2.15: `H_n` separates `x_1 C` and `e_{n-1} C`. -/
  sep : pt cs wa h * pt cs we h < 0
  /-- Lemma 2.2(2): `H_n` is the only hyperplane separating `x_n C` and `x_n s_{i_n} C`. -/
  unique : ∀ γ, IsRoot cs γ → pt cs wb γ * pt cs (t * wb) γ < 0 → hyperplane γ = hyperplane h
  /-- I(n-1): `𝔔_{n-1}` is intersecting. -/
  inter : IsIntersecting cs 𝔔'
  /-- Lemma 3.3(3): every `P ∈ 𝔔_{n-1}` separates `x_1 C` and `x_n C`. -/
  S : ∀ γ, IsRoot cs γ → hyperplane γ ∈ 𝔔' → pt cs wa γ * pt cs wb γ < 0
  /-- U(n-1): no `P ∈ 𝔔_{n-1}` separates `x_1 C` and `e_{n-1} C`. -/
  U : ∀ γ, IsRoot cs γ → hyperplane γ ∈ 𝔔' → 0 < pt cs wa γ * pt cs we γ

/-- The root hyperplane `P` separates the chambers `uC` and `wC`. -/
def SepCh (P : Set (Module.Dual ℝ (B →₀ ℝ))) (u w : W) : Prop :=
  ∃ γ, IsRoot cs γ ∧ P = hyperplane γ ∧ pt cs u γ * pt cs w γ < 0

/-- `𝔄₀ = {P ∈ 𝔔_{n-1} | P separates x_1 C and e_n C}` (paper, §3.1). -/
def setA0 (wa we t : W) (𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) :
    Set (Set (Module.Dual ℝ (B →₀ ℝ))) :=
  {P | P ∈ 𝔔' ∧ SepCh cs P wa (t * we)}

/-- The next layer (paper, §3.1): the `P ∈ 𝔔_{n-1}`, not in the union `𝔘` of the previous
layers, which do not intersect pairwise with `σ_n 𝔄'`, where `𝔄'` is the last layer. -/
def nextLayer (t : W) (𝔔' 𝔄' 𝔘 : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) :
    Set (Set (Module.Dual ℝ (B →₀ ℝ))) :=
  {P | P ∈ 𝔔' ∧ P ∉ 𝔘 ∧
    ∃ Q ∈ 𝔄', ¬(P ∩ dualAct cs t '' Q ∩ titsConeInterior cs).Nonempty}

/-- The pairs `(𝔄_i, 𝔄_0 ∪ ⋯ ∪ 𝔄_i)`. -/
def layerAux (wa we t : W) (𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) :
    ℕ → Set (Set (Module.Dual ℝ (B →₀ ℝ))) × Set (Set (Module.Dual ℝ (B →₀ ℝ)))
  | 0 => (setA0 cs wa we t 𝔔', setA0 cs wa we t 𝔔')
  | i + 1 =>
    (nextLayer cs t 𝔔' (layerAux wa we t 𝔔' i).1 (layerAux wa we t 𝔔' i).2,
      (layerAux wa we t 𝔔' i).2 ∪
        nextLayer cs t 𝔔' (layerAux wa we t 𝔔' i).1 (layerAux wa we t 𝔔' i).2)

/-- The layer `𝔄_i` (paper, §3.1). -/
def layer (wa we t : W) (𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) (i : ℕ) :
    Set (Set (Module.Dual ℝ (B →₀ ℝ))) :=
  (layerAux cs wa we t 𝔔' i).1

/-- `𝔄 = ⨆_i 𝔄_i` (3.2). -/
def setA (wa we t : W) (𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) :
    Set (Set (Module.Dual ℝ (B →₀ ℝ))) :=
  ⋃ i, layer cs wa we t 𝔔' i

/-- `𝔅 = 𝔔_{n-1} ∖ 𝔄` (3.2). -/
def setB (wa we t : W) (𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) :
    Set (Set (Module.Dual ℝ (B →₀ ℝ))) :=
  𝔔' \ setA cs wa we t 𝔔'

/-- `𝔅_σ = {P ∈ 𝔔_{n-1} | σ_n P separates x_1 C and e_n C}` (paper, §3.2). -/
def setBσ (wa we t : W) (𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) :
    Set (Set (Module.Dual ℝ (B →₀ ℝ))) :=
  {P | P ∈ 𝔔' ∧ SepCh cs (dualAct cs t '' P) wa (t * we)}

/-- `𝔔_n = σ_n(𝔄) ∪ 𝔅 ∪ {H_n}` (3.2). -/
def nextSet (wa we t : W) (h : B →₀ ℝ) (𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) :
    Set (Set (Module.Dual ℝ (B →₀ ℝ))) :=
  (fun P => dualAct cs t '' P) '' setA cs wa we t 𝔔' ∪ setB cs wa we t 𝔔' ∪ {hyperplane h}

/-- `σ_n Q ∩ P ∩ U° = ∅` for two members `Q`, `P` of `𝔔_{n-1}`: condition (3.4) for a pair of
consecutive hyperplanes. -/
def Link (t : W) (𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ))))
    (Q P : Set (Module.Dual ℝ (B →₀ ℝ))) : Prop :=
  Q ∈ 𝔔' ∧ P ∈ 𝔔' ∧ ¬(P ∩ dualAct cs t '' Q ∩ titsConeInterior cs).Nonempty

/-- `Chain Q P`: there is a sequence `P_0 ∈ 𝔄₀, P_1, …, P_{j-1} = Q, P_j = P` in `𝔔_{n-1}`
satisfying (3.4), i.e. `σ_n P_m ∩ P_{m+1} ∩ U° = ∅` for all `m < j` (paper, §3.4). -/
inductive Chain (wa we t : W) (𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) :
    Set (Module.Dual ℝ (B →₀ ℝ)) → Set (Module.Dual ℝ (B →₀ ℝ)) → Prop
  | base {Q P} : Q ∈ setA0 cs wa we t 𝔔' → Link cs t 𝔔' Q P → Chain wa we t 𝔔' Q P
  | step {R Q P} : Chain wa we t 𝔔' R Q → Link cs t 𝔔' Q P → Chain wa we t 𝔔' Q P

section

variable {cs}
variable {wa wb we t : W} {h : B →₀ ℝ} {𝔔' : Set (Set (Module.Dual ℝ (B →₀ ℝ)))}

theorem sepCh_hyperplane_iff {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (u w : W) :
    SepCh cs (hyperplane γ) u w ↔ pt cs u γ * pt cs w γ < 0 := by
  constructor
  · rintro ⟨γ', hγ', heq, hlt⟩
    rwa [pt_mul_pt_eq_of_hyperplane_eq cs hγ hγ' heq]
  · intro hlt
    exact ⟨γ, hγ, rfl, hlt⟩

theorem hyperplane_mem_setA0_iff {γ : B →₀ ℝ} (hγ : IsRoot cs γ) :
    hyperplane γ ∈ setA0 cs wa we t 𝔔' ↔
      hyperplane γ ∈ 𝔔' ∧ pt cs wa γ * pt cs (t * we) γ < 0 := by
  show (hyperplane γ ∈ 𝔔' ∧ SepCh cs (hyperplane γ) wa (t * we)) ↔ _
  rw [sepCh_hyperplane_iff hγ]

/-! ### The layers -/

theorem layer_subset (i : ℕ) : layer cs wa we t 𝔔' i ⊆ 𝔔' := by
  cases i with
  | zero => exact fun P hP => hP.1
  | succ i => exact fun P hP => hP.1

theorem acc_subset_setA (i : ℕ) :
    (layerAux cs wa we t 𝔔' i).2 ⊆ setA cs wa we t 𝔔' := by
  induction i with
  | zero => exact fun P hP => Set.mem_iUnion.mpr ⟨0, hP⟩
  | succ i ih =>
    rintro P (hP | hP)
    · exact ih hP
    · exact Set.mem_iUnion.mpr ⟨i + 1, hP⟩

theorem setA_subset : setA cs wa we t 𝔔' ⊆ 𝔔' := by
  intro P hP
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hP
  exact layer_subset i hi

theorem setA0_subset_setA : setA0 cs wa we t 𝔔' ⊆ setA cs wa we t 𝔔' :=
  fun _ hP => Set.mem_iUnion.mpr ⟨0, hP⟩

theorem Chain.link {Q P : Set (Module.Dual ℝ (B →₀ ℝ))} (hc : Chain cs wa we t 𝔔' Q P) :
    Link cs t 𝔔' Q P := by
  cases hc with
  | base _ hl => exact hl
  | step _ hl => exact hl

/-- Every hyperplane of the layer `𝔄_{i+1}` is the end of a chain starting in `𝔄₀`. -/
theorem exists_chain (i : ℕ) {P : Set (Module.Dual ℝ (B →₀ ℝ))}
    (hP : P ∈ layer cs wa we t 𝔔' (i + 1)) :
    ∃ Q ∈ layer cs wa we t 𝔔' i, Chain cs wa we t 𝔔' Q P := by
  induction i generalizing P with
  | zero =>
    obtain ⟨hP1, -, Q, hQ, hn⟩ := hP
    exact ⟨Q, hQ, Chain.base hQ ⟨layer_subset 0 hQ, hP1, hn⟩⟩
  | succ i ih =>
    obtain ⟨hP1, -, Q, hQ, hn⟩ := hP
    obtain ⟨R, -, hR⟩ := ih hQ
    exact ⟨Q, hQ, Chain.step hR ⟨layer_subset _ hQ, hP1, hn⟩⟩

/-- **Lemma 3.13.** Let `g₁, g₂ ∈ H_n^{x_1,-} ∩ (σ_n P)^{x_1,-}` be separated by `P = H_γ`. Then
`P ∩ H_n^{x_1,-} = P ∩ (σ_n P)^{x_1,-}`: a point `f ∈ P` lies in `H_n^{x_1,-}` if and only if it
lies in `(σ_n P)^{x_1,-}`. Here `a` is a point of `x_1 C`, and `H^{x_1,-}` is the open half space
of `H` not containing `x_1 C`. -/
theorem lemma_3_13 (a : Module.Dual ℝ (B →₀ ℝ)) {γ : B →₀ ℝ} {g₁ g₂ : Module.Dual ℝ (B →₀ ℝ)}
    (h1 : g₁ h * a h < 0) (h1' : g₁ (refl M h γ) * a (refl M h γ) < 0)
    (h2 : g₂ h * a h < 0) (h2' : g₂ (refl M h γ) * a (refl M h γ) < 0)
    (hsep : g₁ γ * g₂ γ < 0) {f : Module.Dual ℝ (B →₀ ℝ)} (hf : f ∈ hyperplane γ) :
    f h * a h < 0 ↔ f (refl M h γ) * a (refl M h γ) < 0 := by
  -- a point `g` of `P` in both half spaces
  obtain ⟨s, u, hs, hu, hsu, hg⟩ := exists_convex_combination_apply_eq_zero γ hsep.le
  have c1 := convex_halfSpace (B := B) h (a h) h1 h2 hs hu hsu
  have c2 := convex_halfSpace (B := B) (refl M h γ) (a (refl M h γ)) h1' h2' hs hu hsu
  have c1' : (s • g₁ + u • g₂) h * a h < 0 := c1
  have c2' : (s • g₁ + u • g₂) (refl M h γ) * a (refl M h γ) < 0 := c2
  -- on `P`, the value at `σ_n γ` is a multiple of the value at `h`
  have key : ∀ f' : Module.Dual ℝ (B →₀ ℝ), f' γ = 0 →
      f' (refl M h γ) = -(2 * bil M h γ) * f' h := by
    intro f' hf'
    rw [refl_apply, map_sub, map_smul, hf', smul_eq_mul]
    ring
  have hf' : f γ = 0 := hf
  rw [key _ hg] at c2'
  rw [key _ hf']
  have e1 : -(2 * bil M h γ) * (s • g₁ + u • g₂) h * a (refl M h γ) =
      (-(2 * bil M h γ) * a (refl M h γ)) * (s • g₁ + u • g₂) h := by ring
  have e2 : -(2 * bil M h γ) * f h * a (refl M h γ) =
      f h * (-(2 * bil M h γ) * a (refl M h γ)) := by ring
  rw [e1] at c2'
  rw [e2]
  have hpk : 0 < a h * (-(2 * bil M h γ) * a (refl M h γ)) :=
    mul_pos_of_mul_neg_of_mul_neg (by rwa [mul_comm]) c2'
  exact mul_neg_iff_of_mul_pos hpk

namespace Step

variable (st : Step cs wa wb we t h 𝔔')
include st

/-! ### The reflection `σ_n` -/

theorem rho_t_inv : rho cs t⁻¹ = refl M h := by
  have h1 : rho cs t⁻¹ * rho cs t = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : refl M h * refl M h = 1 := refl_mul_refl_self st.isRoot.bil_self
  calc rho cs t⁻¹ = rho cs t⁻¹ * (refl M h * refl M h) := by rw [h2, mul_one]
    _ = rho cs t⁻¹ * rho cs t * refl M h := by rw [st.rho_t, mul_assoc]
    _ = refl M h := by rw [h1, one_mul]

/-- `⟨σ_n f, γ⟩ = ⟨f, σ_n γ⟩` for the point `f` of the chamber `wC`. -/
theorem pt_t_mul (w : W) (γ : B →₀ ℝ) : pt cs (t * w) γ = pt cs w (refl M h γ) := by
  rw [pt_mul_apply, st.rho_t_inv]

theorem pt_refl (w : W) (γ : B →₀ ℝ) : pt cs w (refl M h γ) = pt cs (t * w) γ :=
  (st.pt_t_mul w γ).symm

theorem pt_t_mul_refl (w : W) (γ : B →₀ ℝ) : pt cs (t * w) (refl M h γ) = pt cs w γ := by
  rw [st.pt_t_mul, refl_refl st.isRoot.bil_self]

theorem pt_t_mul_h (w : W) : pt cs (t * w) h = -pt cs w h := by
  rw [st.pt_t_mul, refl_self st.isRoot.bil_self, map_neg]

theorem isRoot_refl {γ : B →₀ ℝ} (hγ : IsRoot cs γ) : IsRoot cs (refl M h γ) :=
  st.isRoot.map_refl hγ

/-- `σ_n H_γ = H_{σ_n γ}`. -/
theorem image_hyperplane (γ : B →₀ ℝ) :
    dualAct cs t '' hyperplane γ = hyperplane (refl M h γ) := by
  rw [dualAct_image_hyperplane, st.rho_t]

theorem exists_root {P : Set (Module.Dual ℝ (B →₀ ℝ))} (hP : P ∈ 𝔔') :
    ∃ γ, IsRoot cs γ ∧ P = hyperplane γ := by
  obtain ⟨γ, hγ, rfl⟩ := st.inter.1 hP
  exact ⟨γ, hγ.isRoot, rfl⟩

/-- `σ_n` preserves `U°`, hence the relation "meet in `U°`". -/
theorem meet_refl [Finite B] {γ δ : B →₀ ℝ} (hm : Meet cs γ δ) :
    Meet cs (refl M h γ) (refl M h δ) := by
  obtain ⟨f, ⟨h1, h2⟩, h3⟩ := hm
  have key : ∀ v : B →₀ ℝ, (dualAct cs t f) (refl M h v) = f v := by
    intro v
    show f (rho cs t⁻¹ (refl M h v)) = f v
    rw [st.rho_t_inv, refl_refl st.isRoot.bil_self]
  refine ⟨dualAct cs t f, ⟨?_, ?_⟩, dualAct_mem_titsConeInterior cs t h3⟩
  · show (dualAct cs t f) (refl M h γ) = 0
    rw [key]
    exact h1
  · show (dualAct cs t f) (refl M h δ) = 0
    rw [key]
    exact h2

theorem meet_refl_left_iff [Finite B] {γ δ : B →₀ ℝ} :
    Meet cs (refl M h γ) δ ↔ Meet cs γ (refl M h δ) := by
  constructor
  · intro hm
    have := st.meet_refl hm
    rwa [refl_refl st.isRoot.bil_self] at this
  · intro hm
    have := st.meet_refl hm
    rwa [refl_refl st.isRoot.bil_self] at this

theorem hyperplane_mem_setBσ_iff {γ : B →₀ ℝ} (hγ : IsRoot cs γ) :
    hyperplane γ ∈ setBσ cs wa we t 𝔔' ↔
      hyperplane γ ∈ 𝔔' ∧ pt cs (t * wa) γ * pt cs we γ < 0 := by
  show (hyperplane γ ∈ 𝔔' ∧ SepCh cs (dualAct cs t '' hyperplane γ) wa (t * we)) ↔ _
  rw [st.image_hyperplane, sepCh_hyperplane_iff (st.isRoot_refl hγ), st.pt_refl wa γ,
    st.pt_t_mul_refl we γ]

/-! ### §3.2: Lemmas 3.3–3.7 -/

/-- **Lemma 3.3(1).** `H_n ∉ 𝔔_{n-1}`. -/
theorem lemma_3_3_1 : hyperplane h ∉ 𝔔' :=
  fun hmem => absurd (st.U h st.isRoot hmem) (not_lt.mpr st.sep.le)

/-- **Lemma 3.3(2).** No `P ∈ 𝔔_{n-1}` separates `x_n C` and `x_n s_{i_n} C`. -/
theorem lemma_3_3_2 {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (hP : hyperplane γ ∈ 𝔔') :
    0 < pt cs wb γ * pt cs (t * wb) γ := by
  by_contra hcon
  have hlt : pt cs wb γ * pt cs (t * wb) γ < 0 :=
    lt_of_le_of_ne (not_lt.mp hcon) (mul_ne_zero (pt_ne_zero cs _ hγ) (pt_ne_zero cs _ hγ))
  exact st.lemma_3_3_1 (st.unique γ hγ hlt ▸ hP)

/-- **Lemma 3.3(3).** Every `P ∈ 𝔔_{n-1}` separates `x_1 C` and `x_n C`. -/
theorem lemma_3_3_3 {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (hP : hyperplane γ ∈ 𝔔') :
    pt cs wa γ * pt cs wb γ < 0 :=
  st.S γ hγ hP

/-- **Lemma 3.4.** The hyperplane `H_n` intersects pairwise with `𝔔_{n-1}`. -/
theorem lemma_3_4 [Finite B] {γ : B →₀ ℝ} (hγ : IsRoot cs γ) (hP : hyperplane γ ∈ 𝔔') :
    Meet cs γ h := by
  refine hyperplane_inter_nonempty_of_four_points cs (α := γ) (α' := h) (f₁ := pt cs wa)
    (f₂ := pt cs we) (g₁ := pt cs wb) (g₂ := pt cs (t * wb)) (pt_mem_titsConeInterior cs _)
    (pt_mem_titsConeInterior cs _) (pt_mem_titsConeInterior cs _)
    (pt_mem_titsConeInterior cs _) st.sep (st.U γ hγ hP) ?_ (st.lemma_3_3_2 hγ hP) ?_
  · rw [st.pt_t_mul_h, mul_neg, neg_lt_zero]
    exact mul_self_pos.mpr (pt_ne_zero cs wb st.isRoot)
  · rw [mul_comm]
    exact st.S γ hγ hP

/-- **Lemma 3.5(1).** For `P ∈ 𝔄₀`: `x_1 C`, `σ_n x_1 C`, `e_{n-1} C` lie on the same side of
`P`, while `x_n C`, `x_n s_{i_n} C`, `e_n C` lie on the other side. -/
theorem lemma_3_5_1 {γ : B →₀ ℝ} (hγ : IsRoot cs γ)
    (hA0 : hyperplane γ ∈ setA0 cs wa we t 𝔔') :
    0 < pt cs wa γ * pt cs (t * wa) γ ∧ 0 < pt cs wa γ * pt cs we γ ∧
      pt cs wa γ * pt cs wb γ < 0 ∧ pt cs wa γ * pt cs (t * wb) γ < 0 ∧
        pt cs wa γ * pt cs (t * we) γ < 0 := by
  obtain ⟨hP, hA⟩ := (hyperplane_mem_setA0_iff hγ).mp hA0
  have hS := st.S γ hγ hP
  have hU := st.U γ hγ hP
  have h2 := st.lemma_3_3_2 hγ hP
  -- Lemma 2.13 with `f = e_n C`, `g = x_1 C`, `H = H_n`
  have hd : 0 < pt cs wa γ * pt cs (t * wa) γ := by
    have k1 : 0 < pt cs (t * we) h * pt cs wa h := by
      rw [st.pt_t_mul_h, neg_mul, neg_pos, mul_comm]
      exact st.sep
    have k2 : pt cs (t * we) γ * pt cs wa γ < 0 := by
      rw [mul_comm]
      exact hA
    have k3 : pt cs (t * we) γ * pt cs (t * we) (refl M h γ) < 0 := by
      rw [st.pt_t_mul_refl]
      exact sgn_np hA hU
    have := sameSide_refl_of_separates γ h k1 k2 k3
    rwa [st.pt_refl] at this
  exact ⟨hd, hU, hS, sgn_np (by rwa [mul_comm]) h2, hA⟩

/-- **Lemma 3.5(2).** For `P ∈ 𝔄₀`: `x_1 C`, `σ_n x_1 C`, `e_n C` lie on the same side of
`σ_n P`, while `x_n C`, `x_n s_{i_n} C`, `e_{n-1} C` lie on the other side. -/
theorem lemma_3_5_2 {γ : B →₀ ℝ} (hγ : IsRoot cs γ)
    (hA0 : hyperplane γ ∈ setA0 cs wa we t 𝔔') :
    0 < pt cs wa (refl M h γ) * pt cs (t * wa) (refl M h γ) ∧
      0 < pt cs wa (refl M h γ) * pt cs (t * we) (refl M h γ) ∧
        pt cs wa (refl M h γ) * pt cs wb (refl M h γ) < 0 ∧
          pt cs wa (refl M h γ) * pt cs (t * wb) (refl M h γ) < 0 ∧
            pt cs wa (refl M h γ) * pt cs we (refl M h γ) < 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := st.lemma_3_5_1 hγ hA0
  rw [st.pt_refl wa γ, st.pt_t_mul_refl wa γ, st.pt_t_mul_refl we γ, st.pt_refl wb γ,
    st.pt_t_mul_refl wb γ, st.pt_refl we γ]
  exact ⟨by rwa [mul_comm], sgn_pp h1 h2, sgn_pn h1 h4, sgn_pn h1 h3, sgn_pn h1 h5⟩

/-- **Lemma 3.6.** `𝔄₀ ∩ 𝔅_σ = ∅`. -/
theorem lemma_3_6 {P : Set (Module.Dual ℝ (B →₀ ℝ))} (hP : P ∈ setA0 cs wa we t 𝔔') :
    P ∉ setBσ cs wa we t 𝔔' := by
  intro hB
  obtain ⟨γ, hγ, rfl⟩ := st.exists_root hP.1
  obtain ⟨h1, h2, -⟩ := st.lemma_3_5_1 hγ hP
  have h3 := ((st.hyperplane_mem_setBσ_iff hγ).mp hB).2
  exact absurd (sgn_pp h1 h2) (not_lt.mpr h3.le)

/-- **Lemma 3.7(1).** For `P ∈ 𝔅_σ`: `x_1 C`, `e_{n-1} C`, `e_n C` lie on the same side of `P`,
while `σ_n x_1 C`, `x_n C`, `x_n s_{i_n} C` lie on the other side. -/
theorem lemma_3_7_1 {γ : B →₀ ℝ} (hγ : IsRoot cs γ)
    (hB : hyperplane γ ∈ setBσ cs wa we t 𝔔') :
    0 < pt cs wa γ * pt cs we γ ∧ 0 < pt cs wa γ * pt cs (t * we) γ ∧
      pt cs wa γ * pt cs (t * wa) γ < 0 ∧ pt cs wa γ * pt cs wb γ < 0 ∧
        pt cs wa γ * pt cs (t * wb) γ < 0 := by
  obtain ⟨hP, hσ⟩ := (st.hyperplane_mem_setBσ_iff hγ).mp hB
  have hnA : ¬pt cs wa γ * pt cs (t * we) γ < 0 := fun hlt =>
    st.lemma_3_6 ((hyperplane_mem_setA0_iff hγ).mpr ⟨hP, hlt⟩) hB
  have hE' : 0 < pt cs wa γ * pt cs (t * we) γ := lt_of_le_of_ne (not_lt.mp hnA)
    (mul_ne_zero (pt_ne_zero cs _ hγ) (pt_ne_zero cs _ hγ)).symm
  have hS := st.S γ hγ hP
  have hU := st.U γ hγ hP
  have h2 := st.lemma_3_3_2 hγ hP
  exact ⟨hU, hE', sgn_pn (c := pt cs we γ) (by rwa [mul_comm]) (by rwa [mul_comm]), hS,
    sgn_np (by rwa [mul_comm]) h2⟩

/-- **Lemma 3.7(2).** For `P ∈ 𝔅_σ`: `x_1 C`, `x_n C`, `x_n s_{i_n} C` lie on the same side of
`σ_n P`, while `σ_n x_1 C`, `e_{n-1} C`, `e_n C` lie on the other side. -/
theorem lemma_3_7_2 {γ : B →₀ ℝ} (hγ : IsRoot cs γ)
    (hB : hyperplane γ ∈ setBσ cs wa we t 𝔔') :
    0 < pt cs wa (refl M h γ) * pt cs wb (refl M h γ) ∧
      0 < pt cs wa (refl M h γ) * pt cs (t * wb) (refl M h γ) ∧
        pt cs wa (refl M h γ) * pt cs (t * wa) (refl M h γ) < 0 ∧
          pt cs wa (refl M h γ) * pt cs we (refl M h γ) < 0 ∧
            pt cs wa (refl M h γ) * pt cs (t * we) (refl M h γ) < 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := st.lemma_3_7_1 hγ hB
  rw [st.pt_refl wa γ, st.pt_refl wb γ, st.pt_t_mul_refl wb γ, st.pt_t_mul_refl wa γ,
    st.pt_refl we γ, st.pt_t_mul_refl we γ]
  exact ⟨sgn_nn h3 h5, sgn_nn h3 h4, by rwa [mul_comm], sgn_np h3 h2, sgn_np h3 h1⟩

/-! ### §3.3.1: the property C(n) -/

/-- **Lemma 3.8.** `σ_n(𝔄_i) ∩ 𝔔_{n-1} = ∅` for every `i`. -/
theorem lemma_3_8 [Finite B] (i : ℕ) {P : Set (Module.Dual ℝ (B →₀ ℝ))}
    (hP : P ∈ layer cs wa we t 𝔔' i) : dualAct cs t '' P ∉ 𝔔' := by
  intro hmem
  obtain ⟨γ, hγ, rfl⟩ := st.exists_root (layer_subset i hP)
  rw [st.image_hyperplane] at hmem
  cases i with
  | zero =>
    have hU := st.U _ (st.isRoot_refl hγ) hmem
    obtain ⟨-, -, -, -, h5⟩ := st.lemma_3_5_2 hγ hP
    exact absurd hU (not_lt.mpr h5.le)
  | succ i =>
    obtain ⟨-, -, Q, hQ, hn⟩ := hP
    obtain ⟨δ, hδ, rfl⟩ := st.exists_root (layer_subset i hQ)
    apply hn
    rw [st.image_hyperplane]
    have hm : Meet cs (refl M h γ) δ := st.inter.2 _ hmem _ (layer_subset i hQ)
    exact st.meet_refl_left_iff.mp hm

theorem hyperplane_notMem_image_setA :
    hyperplane h ∉ (fun P => dualAct cs t '' P) '' setA cs wa we t 𝔔' := by
  rintro ⟨P, hP, heq⟩
  obtain ⟨γ, hγ, rfl⟩ := st.exists_root (setA_subset hP)
  have heq' : dualAct cs t '' hyperplane γ = hyperplane h := heq
  rw [st.image_hyperplane] at heq'
  have e1 := st.image_hyperplane (refl M h γ)
  rw [refl_refl st.isRoot.bil_self, heq', st.image_hyperplane, refl_self st.isRoot.bil_self,
    hyperplane_neg] at e1
  exact st.lemma_3_3_1 (e1 ▸ setA_subset hP)

/-- **C(n).** The union `σ_n(𝔄) ∪ 𝔅 ∪ {H_n}` is disjoint, so `|𝔔_n| = |𝔔_{n-1}| + 1`. -/
theorem encard_nextSet [Finite B] :
    (nextSet cs wa we t h 𝔔').encard = 𝔔'.encard + 1 := by
  have hinj : Function.Injective fun P : Set (Module.Dual ℝ (B →₀ ℝ)) => dualAct cs t '' P :=
    Set.image_injective.mpr (dualAct_injective cs t)
  have hdisj : Disjoint ((fun P => dualAct cs t '' P) '' setA cs wa we t 𝔔')
      (setB cs wa we t 𝔔') := by
    rw [Set.disjoint_left]
    rintro _ ⟨P, hP, rfl⟩ hB
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hP
    exact st.lemma_3_8 i hi hB.1
  have hnot : hyperplane h ∉
      (fun P => dualAct cs t '' P) '' setA cs wa we t 𝔔' ∪ setB cs wa we t 𝔔' := by
    rintro (h1 | h1)
    · exact st.hyperplane_notMem_image_setA h1
    · exact st.lemma_3_3_1 h1.1
  have e1 : (setB cs wa we t 𝔔').encard + (setA cs wa we t 𝔔').encard = 𝔔'.encard :=
    Set.encard_sdiff_add_encard_of_subset setA_subset
  unfold nextSet
  rw [Set.union_singleton, Set.encard_insert_of_notMem hnot, Set.encard_union_eq hdisj,
    hinj.encard_image, ← e1, add_comm (setA cs wa we t 𝔔').encard]

/-! ### §3.3.2: the property I(n) -/

omit st in
/-- **Lemma 3.9.** The sets `σ_n(𝔄)` and `𝔅` intersect pairwise. -/
theorem lemma_3_9 : IntersectPairwise cs ((fun P => dualAct cs t '' P) '' setA cs wa we t 𝔔')
    (setB cs wa we t 𝔔') := by
  rintro _ ⟨P, hP, rfl⟩ Q hQ
  by_contra hcon
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hP
  apply hQ.2
  refine Set.mem_iUnion.mpr ⟨i + 1, hQ.1, fun hacc => hQ.2 (acc_subset_setA i hacc), P, hi, ?_⟩
  rwa [Set.inter_comm Q (dualAct cs t '' P)]

/-- **Lemma 3.10.** The hyperplane `H_n` intersects pairwise with `σ_n(𝔄) ∪ 𝔅`. -/
theorem lemma_3_10 [Finite B] : IntersectPairwise cs {hyperplane h}
    ((fun P => dualAct cs t '' P) '' setA cs wa we t 𝔔' ∪ setB cs wa we t 𝔔') := by
  rintro _ rfl P (⟨P', hP', rfl⟩ | hP)
  · obtain ⟨γ, hγ, rfl⟩ := st.exists_root (setA_subset hP')
    beta_reduce
    rw [st.image_hyperplane]
    have hm := st.meet_refl (st.lemma_3_4 hγ (setA_subset hP'))
    rw [refl_self st.isRoot.bil_self, meet_neg_right_iff] at hm
    exact hm.symm
  · obtain ⟨γ, hγ, rfl⟩ := st.exists_root hP.1
    exact (st.lemma_3_4 hγ hP.1).symm

/-- **I(n).** The set `𝔔_n = σ_n(𝔄) ∪ 𝔅 ∪ {H_n}` is intersecting. -/
theorem isIntersecting_nextSet [Finite B] : IsIntersecting cs (nextSet cs wa we t h 𝔔') := by
  have hA : IsIntersecting cs (setA cs wa we t 𝔔') :=
    ⟨setA_subset.trans st.inter.1,
      fun P hP Q hQ => st.inter.2 P (setA_subset hP) Q (setA_subset hQ)⟩
  have hσA := hA.image_dualAct cs t
  have hH : hyperplane h ∈ rootHyperplanes cs := hyperplane_mem_rootHyperplanes cs st.isRoot
  have h9 : IntersectPairwise cs ((fun P => dualAct cs t '' P) '' setA cs wa we t 𝔔')
      (setB cs wa we t 𝔔') := lemma_3_9
  have h10 := st.lemma_3_10
  have hHH : (hyperplane h ∩ hyperplane h ∩ titsConeInterior cs).Nonempty := by
    rw [Set.inter_self]
    exact hyperplane_inter_titsConeInterior_nonempty cs st.isRoot
  constructor
  · rintro P ((hP | hP) | rfl)
    · exact hσA.1 hP
    · exact st.inter.1 hP.1
    · exact hH
  · rintro P ((hP | hP) | rfl) Q ((hQ | hQ) | rfl)
    · exact hσA.2 P hP Q hQ
    · exact h9 P hP Q hQ
    · rw [Set.inter_comm P]
      exact h10 _ rfl P (Or.inl hP)
    · rw [Set.inter_comm P]
      exact h9 Q hQ P hP
    · exact st.inter.2 P hP.1 Q hQ.1
    · rw [Set.inter_comm P]
      exact h10 _ rfl P (Or.inr hP)
    · exact h10 _ rfl Q (Or.inl hQ)
    · exact h10 _ rfl Q (Or.inr hQ)
    · exact hHH

/-! ### §3.4: Proposition 3.11 -/

/-- **Lemma 3.12.** Let `P_{j-2} = H_α`, `P_{j-1} = H_β`, `P_j = H_γ` be consecutive hyperplanes
of a chain. Then `P_{j-2} ∩ H_n ∩ U°` and `P_j ∩ H_n ∩ U°` lie on the same side of
`σ_n P_{j-1}`. -/
theorem lemma_3_12 [Finite B] {α β γ : B →₀ ℝ} (hα : hyperplane α ∈ 𝔔')
    (hγ : hyperplane γ ∈ 𝔔') (h1 : ¬Meet cs (refl M h α) β) (h2 : ¬Meet cs (refl M h β) γ)
    {f₁ f₂ : Module.Dual ℝ (B →₀ ℝ)}
    (hf₁ : f₁ ∈ hyperplane γ ∩ hyperplane h ∩ titsConeInterior cs)
    (hf₂ : f₂ ∈ hyperplane α ∩ hyperplane h ∩ titsConeInterior cs) :
    0 < f₁ (refl M h β) * f₂ (refl M h β) := by
  obtain ⟨g, ⟨hgα, hgγ⟩, hgU⟩ := st.inter.2 _ hα _ hγ
  have h1' : ¬Meet cs (refl M h β) α := fun hm => h1 (st.meet_refl_left_iff.mpr hm.symm)
  have e1 : 0 < f₁ (refl M h β) * g (refl M h β) :=
    mul_pos_of_not_meet h2 hf₁.1.1 hf₁.2 hgγ hgU
  have e2 : 0 < f₂ (refl M h β) * g (refl M h β) :=
    mul_pos_of_not_meet h1' hf₂.1.1 hf₂.2 hgα hgU
  exact mul_pos_of_mul_pos_of_mul_pos e1 e2

/-- **Lemma 3.14.** For consecutive hyperplanes `P_{j-1} = Q`, `P_j = P` of a chain:
`P_j ∩ P_{j-1} ∩ U° ⊆ H_n^{x_1,-}`. -/
theorem lemma_3_14 [Finite B] {Q P : Set (Module.Dual ℝ (B →₀ ℝ))}
    (hc : Chain cs wa we t 𝔔' Q P) :
    ∀ f ∈ P ∩ Q ∩ titsConeInterior cs, f h * pt cs wa h < 0 := by
  induction hc with
  | @base Q P hQ hl =>
    -- the case `j = 1`: `Q = P_0 ∈ 𝔄₀`, `P = P_1`
    obtain ⟨hQ', hP, hn⟩ := hl
    obtain ⟨α, hα, rfl⟩ := st.exists_root hQ'
    obtain ⟨β, hβ, rfl⟩ := st.exists_root hP
    rw [st.image_hyperplane] at hn
    have hn' : ¬Meet cs (refl M h α) β := fun hm => hn hm.symm
    rintro f ⟨⟨hfβ, hfα⟩, hfU⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := st.lemma_3_5_2 hα hQ
    obtain ⟨d1, d2, d3, d4, d5⟩ := st.lemma_3_5_1 hα hQ
    -- (a) `P_1` separates `e_{n-1} C` and `x_n C`
    have ha : pt cs we β * pt cs wb β ≤ 0 := by
      have hS := st.S β hβ hP
      have hU := st.U β hβ hP
      exact (sgn_pn hU hS).le
    -- (b) both lie in the convex set `(σ_n P_0)^{x_1,-} ∩ U°`
    have hconv : Convex ℝ ({g : Module.Dual ℝ (B →₀ ℝ) |
        g (refl M h α) * pt cs wa (refl M h α) < 0} ∩ titsConeInterior cs) :=
      (convex_halfSpace _ _).inter (convex_titsConeInterior cs)
    obtain ⟨f₀, hf₀β, hf₀half, hf₀U⟩ := hyperplane_inter_nonempty_of_convex hconv β
      (f₁ := pt cs we) (f₂ := pt cs wb)
      ⟨by show pt cs we (refl M h α) * pt cs wa (refl M h α) < 0
          rw [mul_comm]; exact c5, pt_mem_titsConeInterior cs we⟩
      ⟨by show pt cs wb (refl M h α) * pt cs wa (refl M h α) < 0
          rw [mul_comm]; exact c3, pt_mem_titsConeInterior cs wb⟩ ha
    have hf₀half' : f₀ (refl M h α) * pt cs wa (refl M h α) < 0 := hf₀half
    -- so `P_1 ∩ U° ⊆ (σ_n P_0)^{x_1,-}`, in particular (c)
    have hc' : f (refl M h α) * pt cs wa (refl M h α) < 0 := by
      have e := mul_pos_of_not_meet hn' hfβ hfU hf₀β hf₀U
      exact mul_neg_of_mul_pos_of_mul_neg e (by rwa [mul_comm])
    -- (d), (e) and Lemma 3.13 for `P_0`
    have hd : pt cs we α * pt cs (t * wb) α < 0 := sgn_pn d2 d4
    have he1 : pt cs we h * pt cs wa h < 0 := by
      rw [mul_comm]
      exact st.sep
    have he2 : pt cs (t * wb) h * pt cs wa h < 0 := by
      rw [st.pt_t_mul_h, neg_mul, neg_lt_zero, mul_comm]
      exact st.same
    have he3 : pt cs we (refl M h α) * pt cs wa (refl M h α) < 0 := by
      rw [mul_comm]
      exact c5
    have he4 : pt cs (t * wb) (refl M h α) * pt cs wa (refl M h α) < 0 := by
      rw [mul_comm]
      exact c4
    exact (lemma_3_13 (pt cs wa) he1 he3 he2 he4 hd hfα).mpr hc'
  | @step R Q P hc hl ih =>
    -- the case `j ≥ 2`: `R = P_{j-2}`, `Q = P_{j-1}`, `P = P_j`
    obtain ⟨hR, -, hn1⟩ := hc.link
    obtain ⟨hQ, hP, hn2⟩ := hl
    obtain ⟨α, hα, rfl⟩ := st.exists_root hR
    obtain ⟨β, hβ, rfl⟩ := st.exists_root hQ
    obtain ⟨γ, hγ, rfl⟩ := st.exists_root hP
    rw [st.image_hyperplane] at hn1 hn2
    have hn1' : ¬Meet cs (refl M h α) β := fun hm => hn1 hm.symm
    have hn2' : ¬Meet cs (refl M h β) γ := fun hm => hn2 hm.symm
    rintro gp ⟨⟨hgpγ, hgpβ⟩, hgpU⟩
    obtain ⟨gm, ⟨hgmβ, hgmα⟩, hgmU⟩ := st.inter.2 _ hQ _ hR
    obtain ⟨f₁, hf₁⟩ := st.lemma_3_4 hγ hP
    obtain ⟨f₂, hf₂⟩ := st.lemma_3_4 hα hR
    have ih' : gm h * pt cs wa h < 0 := ih gm ⟨⟨hgmβ, hgmα⟩, hgmU⟩
    by_contra hcon
    have e1 : gp h * gm h ≤ 0 := mul_nonpos_of_mul_nonneg_of_mul_neg (not_lt.mp hcon) ih'
    -- (3.7)
    have key : ∀ f' : Module.Dual ℝ (B →₀ ℝ), f' β = 0 →
        f' (refl M h β) = -(2 * bil M h β) * f' h := by
      intro f' hf'
      rw [refl_apply, map_sub, map_smul, hf', smul_eq_mul]
      ring
    have e2 : gp (refl M h β) * gm (refl M h β) ≤ 0 := by
      rw [key gp hgpβ, key gm hgmβ]
      have : -(2 * bil M h β) * gp h * (-(2 * bil M h β) * gm h) =
          (2 * bil M h β) ^ 2 * (gp h * gm h) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) e1
    -- (3.8)
    have e3 : 0 < gp (refl M h β) * f₁ (refl M h β) :=
      mul_pos_of_not_meet hn2' hgpγ hgpU hf₁.1.1 hf₁.2
    have e4 : 0 < f₁ (refl M h β) * f₂ (refl M h β) := st.lemma_3_12 hR hP hn1' hn2' hf₁ hf₂
    have e5 : 0 < f₂ (refl M h β) * gp (refl M h β) := by
      have := mul_pos_of_mul_pos_of_mul_pos (a := f₂ (refl M h β)) (b := gp (refl M h β))
        (c := f₁ (refl M h β)) (by rwa [mul_comm]) e3
      exact this
    have e6 : f₂ (refl M h β) * gm (refl M h β) ≤ 0 :=
      mul_nonpos_of_mul_pos_of_mul_nonpos e5 (by rwa [mul_comm])
    -- then `P_{j-2}` meets `σ_n P_{j-1}` in `U°`, contradicting (3.4)
    obtain ⟨p, hp1, hp2, hp3⟩ := hyperplane_inter_nonempty_of_convex
      ((convex_hyperplane α).inter (convex_titsConeInterior cs)) (refl M h β)
      ⟨hf₂.1.1, hf₂.2⟩ ⟨hgmα, hgmU⟩ e6
    have hm : Meet cs (refl M h β) α := ⟨p, ⟨hp1, hp2⟩, hp3⟩
    exact hn1' (st.meet_refl_left_iff.mpr hm.symm)

/-- **Proposition 3.11.** `𝔅_σ ⊆ 𝔅`, i.e. `𝔄 ∩ 𝔅_σ = ∅`. -/
theorem proposition_3_11 [Finite B] {P : Set (Module.Dual ℝ (B →₀ ℝ))}
    (hP : P ∈ setA cs wa we t 𝔔') : P ∉ setBσ cs wa we t 𝔔' := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hP
  cases i with
  | zero => exact st.lemma_3_6 hi
  | succ i =>
    intro hB
    obtain ⟨Q, -, hc⟩ := exists_chain i hi
    have h14 := st.lemma_3_14 hc
    obtain ⟨hQ', hP', hn⟩ := hc.link
    obtain ⟨β, hβ, rfl⟩ := st.exists_root hQ'
    obtain ⟨γ, hγ, rfl⟩ := st.exists_root hP'
    rw [st.image_hyperplane] at hn
    obtain ⟨-, -, -, -, -⟩ := st.lemma_3_7_1 hγ hB
    obtain ⟨c1, -, c3, c4, -⟩ := st.lemma_3_7_2 hγ hB
    obtain ⟨g, hg⟩ := st.inter.2 _ hP' _ hQ'
    have hgh : g h * pt cs wa h < 0 := h14 g hg
    -- (a), (b) and Lemma 3.13 for `P_i`
    have k1 : pt cs we h * pt cs wa h < 0 := by
      rw [mul_comm]
      exact st.sep
    have k1' : pt cs we (refl M h γ) * pt cs wa (refl M h γ) < 0 := by
      rw [mul_comm]
      exact c4
    have k2 : pt cs (t * wa) h * pt cs wa h < 0 := by
      rw [st.pt_t_mul_h, neg_mul, neg_lt_zero]
      exact mul_self_pos.mpr (pt_ne_zero cs wa st.isRoot)
    have k2' : pt cs (t * wa) (refl M h γ) * pt cs wa (refl M h γ) < 0 := by
      rw [mul_comm]
      exact c3
    have ksep : pt cs we γ * pt cs (t * wa) γ < 0 := by
      rw [mul_comm]
      exact ((st.hyperplane_mem_setBσ_iff hγ).mp hB).2
    -- (c) `σ_n P_i` separates `g ∈ P_{i-1}` and `x_1 C`
    have hgr : g (refl M h γ) * pt cs wa (refl M h γ) < 0 :=
      (lemma_3_13 (pt cs wa) k1 k1' k2 k2' ksep hg.1.1).mp hgh
    -- (d), (e) and Lemma 2.11
    have hm : Meet cs (refl M h γ) β :=
      hyperplane_inter_nonempty_of_separates cs (α := refl M h γ) (α' := β) (f₁ := pt cs wa)
        (f₂ := pt cs wb) (g := g) (pt_mem_titsConeInterior cs wa)
        (pt_mem_titsConeInterior cs wb) (st.S β hβ hQ') c1 hg.1.2 hg.2 hgr
    exact hn (st.meet_refl_left_iff.mp hm)

/-! ### §3.3.3: the properties S(n) and U(n) -/

/-- **S(n).** Every `P ∈ 𝔔_n` separates `x_1 C` and `x_n s_{i_n} C`. -/
theorem S_next [Finite B] {γ : B →₀ ℝ} (hγ : IsRoot cs γ)
    (hmem : hyperplane γ ∈ nextSet cs wa we t h 𝔔') :
    pt cs wa γ * pt cs (t * wb) γ < 0 := by
  rcases hmem with (⟨P, hP, heq⟩ | hB) | hH
  · -- Case 3: `P ∈ σ_n(𝔄)`
    obtain ⟨δ, hδ, rfl⟩ := st.exists_root (setA_subset hP)
    have heq' : dualAct cs t '' hyperplane δ = hyperplane γ := heq
    rw [st.image_hyperplane] at heq'
    rw [pt_mul_pt_eq_of_hyperplane_eq cs hγ (st.isRoot_refl hδ) heq'.symm, st.pt_refl wa δ,
      st.pt_t_mul_refl wb δ]
    have hPQ := setA_subset hP
    have hnB : ¬pt cs (t * wa) δ * pt cs we δ < 0 := fun hlt =>
      st.proposition_3_11 hP ((st.hyperplane_mem_setBσ_iff hδ).mpr ⟨hPQ, hlt⟩)
    have hE : 0 < pt cs (t * wa) δ * pt cs we δ := lt_of_le_of_ne (not_lt.mp hnB)
      (mul_ne_zero (pt_ne_zero cs _ hδ) (pt_ne_zero cs _ hδ)).symm
    have hU := st.U δ hδ hPQ
    have hS := st.S δ hδ hPQ
    have hAA' : 0 < pt cs wa δ * pt cs (t * wa) δ :=
      sgn_pp (c := pt cs we δ) (by rwa [mul_comm]) (by rwa [mul_comm])
    exact sgn_pn hAA' hS
  · -- Case 2: `P ∈ 𝔅`
    have hS := st.S γ hγ hB.1
    have h2 := st.lemma_3_3_2 hγ hB.1
    exact sgn_np (by rwa [mul_comm]) h2
  · -- Case 1: `P = H_n`
    have hH' : hyperplane γ = hyperplane h := hH
    rw [pt_mul_pt_eq_of_hyperplane_eq cs hγ st.isRoot hH', st.pt_t_mul_h, mul_neg, neg_lt_zero]
    exact st.same

/-- **U(n).** No `P ∈ 𝔔_n` separates `x_1 C` and `e_n C`. -/
theorem U_next [Finite B] {γ : B →₀ ℝ} (hγ : IsRoot cs γ)
    (hmem : hyperplane γ ∈ nextSet cs wa we t h 𝔔') :
    0 < pt cs wa γ * pt cs (t * we) γ := by
  rcases hmem with (⟨P, hP, heq⟩ | hB) | hH
  · -- Case 3: `P ∈ σ_n(𝔄)`
    obtain ⟨δ, hδ, rfl⟩ := st.exists_root (setA_subset hP)
    have heq' : dualAct cs t '' hyperplane δ = hyperplane γ := heq
    rw [st.image_hyperplane] at heq'
    rw [pt_mul_pt_eq_of_hyperplane_eq cs hγ (st.isRoot_refl hδ) heq'.symm, st.pt_refl wa δ,
      st.pt_t_mul_refl we δ]
    have hnB : ¬pt cs (t * wa) δ * pt cs we δ < 0 := fun hlt =>
      st.proposition_3_11 hP ((st.hyperplane_mem_setBσ_iff hδ).mpr ⟨setA_subset hP, hlt⟩)
    exact lt_of_le_of_ne (not_lt.mp hnB)
      (mul_ne_zero (pt_ne_zero cs _ hδ) (pt_ne_zero cs _ hδ)).symm
  · -- Case 2: `P ∈ 𝔅`
    have hnA : ¬pt cs wa γ * pt cs (t * we) γ < 0 := fun hlt =>
      hB.2 (setA0_subset_setA ((hyperplane_mem_setA0_iff hγ).mpr ⟨hB.1, hlt⟩))
    exact lt_of_le_of_ne (not_lt.mp hnA)
      (mul_ne_zero (pt_ne_zero cs _ hγ) (pt_ne_zero cs _ hγ)).symm
  · -- Case 1: `P = H_n`
    have hH' : hyperplane γ = hyperplane h := hH
    rw [pt_mul_pt_eq_of_hyperplane_eq cs hγ st.isRoot hH', st.pt_t_mul_h, mul_neg, neg_pos]
    exact st.sep

/-- The inductive step of Theorem 3.1: the set `𝔔_n = σ_n(𝔄) ∪ 𝔅 ∪ {H_n}` satisfies I(n),
C(n), H(n), S(n) and U(n). -/
theorem exists_next [Finite B] :
    ∃ 𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ))), IsIntersecting cs 𝔔 ∧
      𝔔.encard = 𝔔'.encard + 1 ∧ hyperplane h ∈ 𝔔 ∧
      (∀ γ, IsRoot cs γ → hyperplane γ ∈ 𝔔 → pt cs wa γ * pt cs (t * wb) γ < 0) ∧
      (∀ γ, IsRoot cs γ → hyperplane γ ∈ 𝔔 → 0 < pt cs wa γ * pt cs (t * we) γ) :=
  ⟨nextSet cs wa we t h 𝔔', st.isIntersecting_nextSet, st.encard_nextSet,
    Or.inr rfl, fun _ hγ hmem => st.S_next hγ hmem, fun _ hγ hmem => st.U_next hγ hmem⟩

end Step

end

end LusztigBound
