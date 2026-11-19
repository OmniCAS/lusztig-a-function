/-
Finite Coxeter groups and their Hecke algebras by tables: the computable part.

A finite Coxeter group with `n` elements is described by tables on `Fin n` (`Tables`): the word
chosen for each element, the left multiplication by the simple reflections, the lengths, the
weights of the simple reflections. Elements of the Hecke algebra are written as lists of integer
monomials `c v^k X_w` (`Vec`), where `X_w` is `T_w` or `c_w` depending on the interpretation. All
functions here are structurally recursive, so that the kernel can evaluate them (`decide`). The
interpretations and the correctness theorems are in `LusztigBound/Compute/Hecke.lean`.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

namespace LusztigBound

namespace Compute

/-- A monomial `c v^k X_w`, written `(k, w, c)`. -/
abbrev Term (n : ℕ) := ℤ × Fin n × ℤ

/-- A finite sum of monomials `c v^k X_w`. -/
abbrev Vec (n : ℕ) := List (Term n)

/-- The tables describing a finite Coxeter group with `n` elements and a weight on its simple
reflections. -/
structure Tables (B : Type*) (n : ℕ) where
  /-- All simple reflections. -/
  gens : List B
  /-- The identity element. -/
  one : Fin n
  /-- A word for each element. -/
  word : Fin n → List B
  /-- Left multiplication by a simple reflection. -/
  sm : B → Fin n → Fin n
  /-- The length of each element. -/
  len : Fin n → ℕ
  /-- The weight of each simple reflection. -/
  wt : B → ℕ

namespace Tables

variable {B : Type*} {n : ℕ} (tb : Tables B n)

/-- The product `x y`, by left multiplication along the word of `x`. -/
def mul (x y : Fin n) : Fin n :=
  (tb.word x).foldr tb.sm y

/-- The lengths are right: `len 1 = 0`, `len (sw) ≤ len w + 1`, and every `w ≠ 1` has some `s`
with `len (sw) < len w`. These local conditions determine the length function. -/
def LenOK : Prop :=
  tb.len tb.one = 0 ∧ (∀ i ∈ tb.gens, ∀ w, tb.len (tb.sm i w) ≤ tb.len w + 1) ∧
    ∀ w, w ≠ tb.one → ∃ i ∈ tb.gens, tb.len (tb.sm i w) < tb.len w

instance : Decidable tb.LenOK := by
  unfold LenOK; infer_instance

/-- Left multiplication by `T_s` on monomials `c v^k T_w`:
`T_s T_w = T_{sw}` if `sw > w`, and `T_s T_w = T_{sw} + (v^{L(s)} - v^{-L(s)}) T_w` if `sw < w`. -/
def lT (i : B) : Vec n → Vec n
  | [] => []
  | (k, w, c) :: l =>
    if tb.len (tb.sm i w) < tb.len w then
      (k, tb.sm i w, c) :: (k + tb.wt i, w, c) :: (k - tb.wt i, w, -c) :: lT i l
    else (k, tb.sm i w, c) :: lT i l

end Tables

/-- Multiplication by `c v^k`. -/
def scale (k c : ℤ) {n : ℕ} : Vec n → Vec n
  | [] => []
  | (k', w, c') :: l => (k + k', w, c * c') :: scale k c l

/-- Multiplication by `c (v^d + v^{-d})` for `d > 0`, by `c` for `d = 0`. -/
def scaleSym (c : ℤ) (d : ℕ) {n : ℕ} (l : Vec n) : Vec n :=
  if d = 0 then scale 0 c l else scale d c l ++ scale (-d) c l

/-- `t` comes before `a` in the order used by `canon`. -/
def keyLt {n : ℕ} (t a : Term n) : Bool :=
  decide (t.2.1.val < a.2.1.val) || (decide (t.2.1 = a.2.1) && decide (t.1 < a.1))

/-- Insert a monomial with non-zero coefficient into a list, merging it with a monomial of the
same `(k, w)`. -/
def insNZ {n : ℕ} (t : Term n) : Vec n → Vec n
  | [] => [t]
  | a :: l =>
    if a.1 = t.1 ∧ a.2.1 = t.2.1 then
      (if a.2.2 + t.2.2 = 0 then l else (a.1, a.2.1, a.2.2 + t.2.2) :: l)
    else if keyLt t a then t :: a :: l else a :: insNZ t l

/-- Insert a monomial. -/
def ins {n : ℕ} (t : Term n) (l : Vec n) : Vec n :=
  if t.2.2 = 0 then l else insNZ t l

/-- A normal form: monomials sorted and merged, zeros dropped. -/
def canon {n : ℕ} (l : Vec n) : Vec n :=
  l.foldr ins []

/-- The coefficient of `v^k X_w` in `l`. -/
def coeffAt {n : ℕ} : Vec n → Fin n → ℤ → ℤ
  | [], _, _ => 0
  | (k', w', c) :: l, w, k => (if w' = w ∧ k' = k then c else 0) + coeffAt l w k

/-- An expression `∑ c (v^d + v^{-d}) X_{i₁} ⋯ X_{i_m}` (`c` alone if `d = 0`): a polynomial in
the `X_i` with coefficients fixed by `v ↦ v⁻¹`. -/
abbrev Expr (B : Type*) := List (ℤ × ℕ × List B)

/-- Apply the expression `E` to `x`, with `act i` the left multiplication by `X_i`. -/
def evalExpr {B : Type*} {n : ℕ} (act : B → Vec n → Vec n) : Expr B → Vec n → Vec n
  | [], _ => []
  | (c, d, word) :: E, x => scaleSym c d (word.foldr act x) ++ evalExpr act E x

namespace Tables

variable {B : Type*} {n : ℕ} (tb : Tables B n)

/-- Left multiplication by `c_s = T_s + v^{-L(s)}` in the standard basis, normalized. -/
def lCT (i : B) (l : Vec n) : Vec n :=
  canon (tb.lT i l ++ scale (-(tb.wt i : ℤ)) 1 l)

/-- The expansion in the standard basis of the expression `E`, applied to `T_1`. -/
def klVec (E : Expr B) : Vec n :=
  canon (evalExpr tb.lCT E [(0, tb.one, 1)])

/-- `l = T_w` modulo `∑_y v⁻¹ ℤ[v⁻¹] T_y`: the only monomial with `k ≥ 0` is `T_w`. -/
def IsKLVec (w : Fin n) (l : Vec n) : Prop :=
  coeffAt l w 0 = 1 ∧ ∀ t ∈ l, 0 ≤ t.1 → coeffAt l t.2.1 t.1 = if t.2.1 = w ∧ t.1 = 0 then 1 else 0

instance (w : Fin n) (l : Vec n) : Decidable (IsKLVec w l) := by
  unfold IsKLVec; infer_instance

/-- Expand a combination `∑ c v^k c_z` of the Kazhdan–Lusztig basis in the standard basis, the
`c_z` being given by the expressions `E z`. -/
def expandKL (E : Fin n → Expr B) (m : Vec n) : Vec n :=
  m.flatMap fun t => scale t.1 t.2.2 (tb.klVec (E t.2.1))

/-- The tables `E` (the `c_w` as expressions in the `c_s`) and `μ` (`c_s c_w = ∑ μ`) are right:
each `E w` expands to `T_w` modulo `H_{<0}`, and `c_s c_w = ∑ μ_{s,w}` in the standard basis. -/
def KLOK (E : Fin n → Expr B) (μ : B → Fin n → Vec n) : Prop :=
  (∀ w, IsKLVec w (tb.klVec (E w))) ∧
    ∀ i ∈ tb.gens, ∀ w, canon (tb.lCT i (tb.klVec (E w))) = canon (tb.expandKL E (μ i w))

instance (E : Fin n → Expr B) (μ : B → Fin n → Vec n) : Decidable (tb.KLOK E μ) := by
  unfold KLOK; infer_instance

end Tables

variable {B : Type*} {n : ℕ}

/-- Left multiplication by `c_s` in the Kazhdan–Lusztig basis, by the table `μ`, normalized. -/
def lC (μ : B → Fin n → Vec n) (i : B) (l : Vec n) : Vec n :=
  canon (l.flatMap fun t => scale t.1 t.2.2 (μ i t.2.1))

/-- `c_x c_y` in the Kazhdan–Lusztig basis. -/
def prodC (E : Fin n → Expr B) (μ : B → Fin n → Vec n) (x y : Fin n) : Vec n :=
  canon (evalExpr (lC μ) (E x) [(0, y, 1)])

/-! ### Kazhdan–Lusztig elements by recursion, products by rows

For larger groups the `c_w` are given by their expansions `K w` in the standard basis (a
certificate, checked by `KLRecOK`), and `c_x c_y` is computed for all `x` at once (`row`), from
`c_w = c_s c_{w'} - ∑ μ_z c_z` where `w = s w' > w'` and `s` is the first letter of the word
of `w`. -/

/-- The coefficients are invariant under `v ↦ v⁻¹`. -/
def IsSym {n : ℕ} (l : Vec n) : Prop :=
  ∀ t ∈ l, coeffAt l t.2.1 (-t.1) = coeffAt l t.2.1 t.1

instance {n : ℕ} (l : Vec n) : Decidable (IsSym l) := by
  unfold IsSym; infer_instance

namespace Tables

variable {B : Type*} {n : ℕ} (tb : Tables B n)

/-- `c_s c_w` in the Kazhdan–Lusztig basis: `(v^{L(s)} + v^{-L(s)}) c_w` if `sw < w`, the table
`μ` otherwise. -/
def μF (μ : B → Fin n → Vec n) (i : B) (w : Fin n) : Vec n :=
  if tb.len (tb.sm i w) < tb.len w then [(tb.wt i, w, 1), (-(tb.wt i : ℤ), w, 1)] else μ i w

/-- Expand a combination `∑ c v^k c_z` in the standard basis, `K z` being the expansion of
`c_z`. -/
def expandK (K : Fin n → Vec n) (m : Vec n) : Vec n :=
  m.flatMap fun t => scale t.1 t.2.2 (K t.2.1)

/-- The recursion for `w ≠ 1`: with `s` the first letter of the word of `w` and `w' = sw`,
`w' < w` in the numbering, `sw' > w'`, and `μ_{s,w'} = c_w + ∑ μ_z c_z` with `z < w` and
coefficients invariant under `v ↦ v⁻¹`. -/
def ParOK (μ : B → Fin n → Vec n) (w : Fin n) : Prop :=
  match tb.word w with
  | [] => w = tb.one
  | i :: _ =>
    (tb.sm i w).val < w.val ∧ tb.len (tb.sm i w) < tb.len w ∧
      (μ i (tb.sm i w)).head? = some (0, w, 1) ∧
      (∀ t ∈ (μ i (tb.sm i w)).tail, t.2.1.val < w.val) ∧ IsSym (μ i (tb.sm i w)).tail

instance (μ : B → Fin n → Vec n) (w : Fin n) : Decidable (tb.ParOK μ w) := by
  unfold ParOK; split <;> infer_instance

/-- The certificate `K` (expansions of the `c_w`) and the table `μ` are right. -/
def KLRecOK (K : Fin n → Vec n) (μ : B → Fin n → Vec n) : Prop :=
  canon (K tb.one) = [(0, tb.one, 1)] ∧ (∀ w, IsKLVec w (K w)) ∧ (∀ w, tb.ParOK μ w) ∧
    ∀ i ∈ tb.gens, ∀ w, ¬tb.len (tb.sm i w) < tb.len w →
      canon (tb.lCT i (K w)) = canon (expandK K (μ i w))

instance (K : Fin n → Vec n) (μ : B → Fin n → Vec n) : Decidable (tb.KLRecOK K μ) := by
  unfold KLRecOK; infer_instance

/-- Left multiplication by `c_s` in the Kazhdan–Lusztig basis, normalized. -/
def lCF (μ : B → Fin n → Vec n) (i : B) (l : Vec n) : Vec n :=
  canon (l.flatMap fun t => scale t.1 t.2.2 (tb.μF μ i t.2.1))

/-- The right-hand side of `c_w c_y = c_s (c_{w'} c_y) - ∑ μ_z c_z c_y`, the products `c_u c_y`
being looked up in `get`. -/
def recStep (μ : B → Fin n → Vec n) (y : Fin n) (get : Fin n → Vec n) (w : Fin n) : Vec n :=
  match tb.word w with
  | [] => [(0, y, 1)]
  | i :: _ =>
    tb.lCF μ i (get (tb.sm i w)) ++
      ((μ i (tb.sm i w)).tail.flatMap fun t => scale t.1 (-t.2.2) (get t.2.1))

/-- The certificate `P` of the products: `P x y = c_x c_y`, each entry checked against the
recursion. -/
def ProdOK (μ : B → Fin n → Vec n) (P : Fin n → Fin n → Vec n) : Prop :=
  ∀ y w, canon (tb.recStep μ y (fun z => P z y) w) = canon (P w y)

instance (μ : B → Fin n → Vec n) (P : Fin n → Fin n → Vec n) : Decidable (tb.ProdOK μ P) := by
  unfold ProdOK; infer_instance

/-- `c_a` occurs in some `c_s c_b`: `a ←_L b`. -/
def arrowOK (μ : B → Fin n → Vec n) (a b : Fin n) : Bool :=
  tb.gens.any fun i => (tb.μF μ i b).any fun t =>
    decide (t.2.1 = a ∧ coeffAt (tb.μF μ i b) a t.1 ≠ 0)

/-- A chain `a ←_L b₁ ←_L b₂ ←_L ⋯`. -/
def pathOK (μ : B → Fin n → Vec n) : Fin n → List (Fin n) → Bool
  | _, [] => true
  | a, b :: l => tb.arrowOK μ a b && pathOK μ b l

end Tables

end Compute

end LusztigBound
