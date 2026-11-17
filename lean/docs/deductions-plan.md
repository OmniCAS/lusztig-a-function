# Plan: the facts behind P1–P15 and Lusztig's deductions 14.4–14.14

Status on 2026-11-17. The targets are the 24 statements of `Challenge/Deductions.lean`
(13 facts of the book, part A; 11 deductions, part B). Proved so far: 14.9
(`KLData.P9_of_Ptilde_P4_P8`, `LusztigBound/KL/Deductions.lean`) and, outside this file, 14.11
(`p11_of_p4_p9_p10`, certified in `Challenge/Cells.lean`). When all 24 are proved: add
`Solution/Deductions.lean`, `comparator/deductions.json`, a line in
`scripts/comparator/run-all.sh`, and move 14.11 here.

The conjectures P1–P15 themselves are not targets. Note that the auxiliary statement `P̃` can
fail for unequal weights: in the numerical test it fails for `B₂`, `G₂` and `B₃` with unequal
weights and holds for equal weights and for the commutative group `A₁ × A₁` (docstring of
`KLData.Ptilde`). So the deductions with hypothesis `P̃` are useful only where `P̃` holds, for
instance for `L = ℓ`.

## Work packages

Each package is one new file in `LusztigBound/KL/`. "Unlocks" lists the targets it makes
provable; the sizes are estimates.

| Package | Content (Lusztig) | Unlocks | Size |
| --- | --- | --- | --- |
| W1 `KL/Inverse.lean` | the antiautomorphism `♭ : T_w ↦ T_{w⁻¹}` (3.4); it commutes with the bar involution and preserves `H_{<0}`, hence `c_w^♭ = c_{w⁻¹}` (5.6) by the uniqueness of the Kazhdan–Lusztig basis | `klData_h_inv`, `klData_leL_inv`, `klData_leLR_inv`, `klData_a_inv`, `klData_gamma_inv`, `klData_leading_inv`; then 14.4, 14.6, 14.10, 14.14 | 300–400 lines |
| W2 `KL/Ideals.lean` | `c_s = T_s + v^{-L(s)}`; the `c_s` generate `H`; Lemma 8.2: the `c_w` with `w ≤_L w'` span a left ideal | `klData_le_of_h_ne_zero`; then 14.8 (with W1), 14.7, 14.13 | 200–300 |
| W3 `KL/TraceKL.lean` | `τ(c_x c_y) = ∑_z h_{x,y,z} p_{1,z}` and `τ(T_x T_y) = δ_{xy,1}` | `klData_trace`; then 14.5 | 120–200 |
| W4 `KL/Leading.lean` | Proposition 5.4(a): the lowest term of `p_{x,w}` is `v^{L(x)-L(w)}` | `klData_hasLeadingTerms`, `klData_leading_le` | 300–500 |
| W5 `KL/AValues.lean` | the product `c_s c_w` (Theorem 6.6), the ideals of 8.4, Propositions 13.7, 13.8 | `klData_a_one`, `klData_a_pos`, `klData_a_longest` | 400–600 |
| W6 `KL/ParabolicSub.lean` | the subalgebra `H_I` and `c_w` for `w ∈ W_I` (9.9) | 14.12 | 300–500 |

What exists already and can be reused: `HeckeBasis.basis_induction`, `bar`, `eq_bar_of_isBar`,
`kl`, `eq_kl_of_isKL`, `klBasis`, `klStructConst` (`KL/`); `τ` on the standard basis with
`tau_basis_mul_basis`, `tau_mul_comm`, `structConst_symm` (`Sharp/Trace.lean`); the datum lemmas
`KLData.c_eq`, `h_apply`, `a_eq` (`KL/Cells.lean`), which translate statements about a datum `D`
into statements about `hb.kl`, `hb.klStructConst`, `hb.aFun`.

## Order

1. W1, then 14.4, 14.10, 14.14, 14.6 (each a few dozen lines once the symmetry is there).
2. W2, then 14.8.
3. W3, then 14.5.
4. 14.13 (uses 14.4, 14.6, 14.8 through their conclusions P4, P6, P8 only, plus W2).
5. 14.7 (the long computation with the coefficient of `v^{2n}`; needs W2).
6. `p4_p14_of_p1_p2_p3_ptilde`: combine 14.4–14.11, 14.13, 14.14.
7. W6 and 14.12; W4; W5. These three are independent of each other and of steps 2–6.

## How the deductions depend on each other

```text
P̃ ──────────────► P4 (14.4)
P1, P3 ─────────► P5 (14.5)
P2, P3 ─────────► P6 (14.6)
P2, P3, P4, P5 ─► P7 (14.7) ─► P8 (14.8)
P̃, P4, P8 ──────► P9 (14.9, proved) ─► P10 (14.10)
P4, P9, P10 ────► P11 (14.11, certified)
P3, P4, P8 for W and W_I ─► P12 (14.12)
P̃, P2, P3, P4, P6, P8 ───► P13 (14.13)
P6, P13 ────────► P14 (14.14)
```

## Checks to keep

* `python3 scripts/check_p1_p15_small_groups.py` evaluates P1–P15, `P̃` and the 13 facts of
  part A on small groups, exactly as they are written in Lean. Run it after any change to
  `LusztigBound/Defs/Cells.lean` or to part A of `Challenge/Deductions.lean`, and keep the script
  in step with them.
* `Challenge/Deductions.lean` may import only `LusztigBound.Defs.*` and Mathlib
  (`scripts/export_formalization.py --check` enforces it).
