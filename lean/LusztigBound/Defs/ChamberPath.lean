/-
Statement-level definitions for §2.3 and §3 of the paper: the path of chambers
`xC, x s₀ C, x s₀ s₁ C, …, xyC` and the notation `x_n`, `σ_n`, `H_n`, `e_n`.

Positions of the word `ω = s₀ s₁ ⋯ s_{k-1}` are numbered from `0` (the paper numbers them from
`1`). For a deletion sequence `I = {i_1 < ⋯ < i_p}` (a set of positions) the notation of the
paper reads

* `x_n = pathElt cs x ω i_n`, and `x_n s_{i_n} = pathElt cs x ω (i_n + 1)`;
* `H_n = hyperplane (wallRoot cs x ω i_n)`;
* `σ_n = wallRefl cs x ω i_n`;
* `e_{n-1} = reflProd cs x ω I i_n`, and `e_n = reflProd cs x ω I (i_n + 1)`.

This file is part of what the statements of Lemma 2.14, Lemma 2.15, Corollary 2.16 and
Theorem 3.1 in `Challenge/Geometry.lean` mean.
-/
import LusztigBound.Defs.TitsCone

namespace LusztigBound

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `x̃_j = x s₀ s₁ ⋯ s_{j-1}` (paper, §2.3). The chambers
`x̃_0 C = xC, x̃_1 C, …, x̃_k C = xyC` form the path from `xC` to `xyC`. -/
def pathElt (x : W) (ω : List B) (j : ℕ) : W :=
  x * cs.wordProd (ω.take j)

/-- The root `x̃_j α_{s_j}` of the wall `x̃_j H_{α_{s_j}}` between the adjacent chambers
`x̃_j C` and `x̃_{j+1} C`. (It is `0` if `j` is not a position of `ω`.) -/
noncomputable def wallRoot (x : W) (ω : List B) (j : ℕ) : B →₀ ℝ :=
  (ω[j]?).elim 0 fun s => rho cs (pathElt cs x ω j) (simpleRoot s)

/-- The reflection `x̃_j s_j x̃_j⁻¹` in the wall between `x̃_j C` and `x̃_{j+1} C`; it sends
`x̃_j C` to `x̃_{j+1} C`. (It is `1` if `j` is not a position of `ω`.) -/
def wallRefl (x : W) (ω : List B) (j : ℕ) : W :=
  (ω[j]?).elim 1 fun s => pathElt cs x ω j * cs.simple s * (pathElt cs x ω j)⁻¹

/-- `reflProd cs x ω I k` is the product of the reflections `wallRefl cs x ω j` over the
positions `j ∈ I` with `j < k`, later positions to the left. For `I = {i_1 < ⋯ < i_p}` this is
`σ_m ⋯ σ_2 σ_1`, where `i_m` is the last element of `I` smaller than `k`. -/
def reflProd (x : W) (ω : List B) (I : Finset ℕ) : ℕ → W
  | 0 => 1
  | k + 1 => if k ∈ I then wallRefl cs x ω k * reflProd x ω I k else reflProd x ω I k

end LusztigBound
