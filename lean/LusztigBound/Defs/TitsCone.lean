/-
Statement-level definitions for §1.2 and §2.1–2.2 of the paper: the dual space `V*` with the
contragredient action, root hyperplanes, chambers and separation, the Tits cone and its interior,
and intersecting sets. (Deletion sequences, condition (1.3), are in `Defs/Deletion.lean`.)

Together with `Defs/GeomRep.lean` (geometric representation, roots) this file fixes what the
statements of Lemma 2.5 and Theorems 1.4 and 1.5 in `Challenge/Geometry.lean` say.
-/
import LusztigBound.Defs.GeomRep
import LusztigBound.Defs.Deletion
import Mathlib.Data.Set.Card

namespace LusztigBound

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### The dual space `V*`

`V* = Module.Dual ℝ (B →₀ ℝ)` is the space of linear functionals on `V`; the natural pairing
`⟨f, v⟩` is the application `f v`. -/

/-- The contragredient action of `W` on `V*` (paper, §2.1): `(w f)(v) = f(w⁻¹ v)`, so that
`⟨w f, w v⟩ = ⟨f, v⟩`. -/
noncomputable def dualAct (w : W) (f : Module.Dual ℝ (B →₀ ℝ)) : Module.Dual ℝ (B →₀ ℝ) :=
  f.comp (rho cs w⁻¹)

/-- The Euclidean topology on `V*`: the coarsest topology for which the coordinates
`f ↦ ⟨f, α_s⟩` (`s ∈ S`) are continuous. For finite `S` this is the usual topology of the
finite-dimensional real vector space `V*`. -/
@[reducible] noncomputable def dualTopology (B : Type*) :
    TopologicalSpace (Module.Dual ℝ (B →₀ ℝ)) :=
  TopologicalSpace.induced (fun f (i : B) => f (simpleRoot i)) inferInstance

attribute [local instance] dualTopology

/-- The dominant chamber `C = {f ∈ V* | ⟨f, α_s⟩ > 0 for all s ∈ S}`. -/
def fundChamber (B : Type*) : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  {f | ∀ i, 0 < f (simpleRoot i)}

/-- The Tits cone `U = ⋃_{w ∈ W} w C̄`, where `C̄` is the closure of the dominant chamber. -/
def titsCone : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  ⋃ w : W, dualAct cs w '' closure (fundChamber B)

/-- The interior `U°` of the Tits cone. -/
def titsConeInterior : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  interior (titsCone cs)

/-- The hyperplane `H_α = {f ∈ V* | ⟨f, α⟩ = 0}`. -/
def hyperplane (α : B →₀ ℝ) : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  {f | f α = 0}

/-- The set `𝔓 = {H_α | α ∈ Φ⁺}` of root hyperplanes. -/
def rootHyperplanes : Set (Set (Module.Dual ℝ (B →₀ ℝ))) :=
  {H | ∃ α, IsPosRoot cs α ∧ H = hyperplane α}

/-- A subset `𝔔 ⊆ 𝔓` is *intersecting* (paper, Definition 2.8) if `H₁ ∩ H₂ ∩ U° ≠ ∅` for all
`H₁, H₂ ∈ 𝔔`. -/
def IsIntersecting (𝔔 : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) : Prop :=
  𝔔 ⊆ rootHyperplanes cs ∧
    ∀ H₁ ∈ 𝔔, ∀ H₂ ∈ 𝔔, (H₁ ∩ H₂ ∩ titsConeInterior cs).Nonempty

/-! ### Chambers and separation (paper, §2.1) -/

/-- The chamber `wC`. -/
def chamber (w : W) : Set (Module.Dual ℝ (B →₀ ℝ)) :=
  dualAct cs w '' fundChamber B

/-- The hyperplane `H_α` *separates* the sets `A` and `A'` (paper, §2.1): the points of `A` lie
on one side of `H_α` and those of `A'` on the other, i.e. `⟨f, α⟩ ⟨g, α⟩ < 0` for `f ∈ A`,
`g ∈ A'`. (The condition is the same for `α` and `-α`.) -/
def Separates (α : B →₀ ℝ) (A A' : Set (Module.Dual ℝ (B →₀ ℝ))) : Prop :=
  ∀ f ∈ A, ∀ g ∈ A', f α * g α < 0

/-- The sets `A` and `A'` lie on the same side of the hyperplane `H_α`. -/
def SameSide (α : B →₀ ℝ) (A A' : Set (Module.Dual ℝ (B →₀ ℝ))) : Prop :=
  ∀ f ∈ A, ∀ g ∈ A', 0 < f α * g α

/-- Two sets of root hyperplanes *intersect pairwise* (paper, Definition 2.7):
`H₁ ∩ H₂ ∩ U° ≠ ∅` for all `H₁ ∈ 𝔓₁`, `H₂ ∈ 𝔓₂`. -/
def IntersectPairwise (𝔓₁ 𝔓₂ : Set (Set (Module.Dual ℝ (B →₀ ℝ)))) : Prop :=
  ∀ H₁ ∈ 𝔓₁, ∀ H₂ ∈ 𝔓₂, (H₁ ∩ H₂ ∩ titsConeInterior cs).Nonempty

end LusztigBound
