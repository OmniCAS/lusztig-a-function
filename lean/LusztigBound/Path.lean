/-
Deletion paths: the combinatorial index set of the expansion (1.2) of `T_x T_y`.
-/
import Mathlib.GroupTheory.Coxeter.Length

namespace LusztigBound

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `Path cs x ω p z`: reading the word `ω = s₁ s₂ ⋯ s_k` from left to right, starting at `x`,
one can reach `z` using `p` *stays*. At a letter `s` and a current element `u` we may

* *move* to `u * s` (always allowed), or
* *stay* at `u`, which is allowed only if `u * s < u` (i.e. `s` is a right descent of `u`).

The positions of the stays form exactly a sequence `i₁ < ⋯ < i_p` satisfying condition (1.3) of
the paper, the endpoint is `z_I`, and `T_x T_y = ∑_I ξ_I T_{z_I}` (paper, (1.2)). -/
inductive Path : W → List B → ℕ → W → Prop
  | nil (x : W) : Path x [] 0 x
  | move {x z : W} {i : B} {ω : List B} {p : ℕ} :
      Path (x * cs.simple i) ω p z → Path x (i :: ω) p z
  | stay {x z : W} {i : B} {ω : List B} {p : ℕ} :
      cs.IsRightDescent x i → Path x ω p z → Path x (i :: ω) (p + 1) z

variable {cs}

theorem Path.nil_iff {x z : W} {p : ℕ} : Path cs x [] p z ↔ p = 0 ∧ z = x := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Path.nil _

theorem Path.cons_iff {x z : W} {i : B} {ω : List B} {p : ℕ} :
    Path cs x (i :: ω) p z ↔
      Path cs (x * cs.simple i) ω p z ∨
        ∃ q, p = q + 1 ∧ cs.IsRightDescent x i ∧ Path cs x ω q z := by
  constructor
  · intro h
    cases h with
    | move h => exact Or.inl h
    | stay hd h => exact Or.inr ⟨_, rfl, hd, h⟩
  · rintro (h | ⟨q, rfl, hd, h⟩)
    · exact Path.move h
    · exact Path.stay hd h

/-- The number of stays is at most the length of the word. -/
theorem Path.le_length {x z : W} {ω : List B} {p : ℕ} (h : Path cs x ω p z) : p ≤ ω.length := by
  induction h with
  | nil => simp
  | move _ ih => simpa using Nat.le_succ_of_le ih
  | stay _ _ ih => simpa using ih

end LusztigBound
