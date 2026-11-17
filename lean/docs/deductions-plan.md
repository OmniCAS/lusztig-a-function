# The facts behind P1–P15 and Lusztig's deductions 14.4–14.14: how they were proved

Status on 2026-11-17: the 24 statements of `Challenge/Deductions.lean` (13 facts of Lusztig's
book, part A; 11 deductions, part B) are proved in `Solution/Deductions.lean` and accepted by
comparator (`comparator/deductions.json`). The deduction 14.11 is in `Challenge/Cells.lean`.

The conjectures P1–P15 themselves are not proved. The deductions are implications; their
hypotheses `P̃`, P1, P2, P3 are open in general, and the auxiliary statement `P̃` can fail for
unequal weights: in the numerical test it fails for `B₂`, `G₂` and `B₃` with unequal weights and
holds for equal weights and for the commutative group `A₁ × A₁` (docstring of `KLData.Ptilde`).
So the deductions with hypothesis `P̃` are useful only where `P̃` holds, for instance for `L = ℓ`.

## Files

Each package is one file in `LusztigBound/KL/`.

| File | Content (Lusztig) | Targets of `Challenge/Deductions.lean` |
| --- | --- | --- |
| `Inverse.lean` | the antiautomorphism `♭ : T_w ↦ T_{w⁻¹}` (3.4); it reverses products, commutes with the bar involution and maps `c_w` to `c_{w⁻¹}` (5.6) | `klData_h_inv`, `klData_leL_inv`, `klData_leLR_inv`, `klData_a_inv`, `klData_gamma_inv`, `klData_leading_inv` |
| `Ideals.lean` | `c_s = T_s + v^{-L(s)}`; `T_s c_w = v^{L(s)} c_w` for `sw < w` (6.6(b)); Lemma 8.2; one half of Lemma 8.4 | `klData_le_of_h_ne_zero`, `klData_a_one`, `klData_a_pos` |
| `TraceKL.lean` | `τ(XY) = ∑_x [T_x]X [T_{x⁻¹}]Y`, `τ(c_x c_y) ≡ δ_{xy,1}` | `klData_trace` |
| `Leading.lean` | the weight filtration, valuations, the homomorphism `ind : T_w ↦ v^{L(w)}`; the coefficient of `v^{-L(w)}` in `p_{1,w}` is `1` | `klData_hasLeadingTerms`, `klData_leading_le` |
| `AValues.lean` | `deg [T_z](c_x c_y) ≤ L(z)`; the longest element | `klData_a_longest` |
| `Deductions.lean` | 14.4–14.10, 14.13, 14.14 | `p4_of_ptilde`, `p5_of_p1_p3`, `p6_of_p2_p3`, `p7_of_p2_p3_p4_p5`, `p8_of_p7`, `p9_of_ptilde_p4_p8`, `p10_of_p9`, `p13_of_ptilde_p2_p3_p4_p6_p7_p8`, `p14_of_p6_p13`, `p4_p14_of_p1_p2_p3_ptilde` |
| `ParabolicSub.lean` | `IsParabolicSub`, the embedding `H' → H`, `c'_y ↦ c_{ι(y)}` (9.10(d)) | `p12_of_p3_p4_p8` |

What was reused: `HeckeBasis.basis_induction`, `bar`, `eq_bar_of_isBar`, `kl`,
`eq_zero_of_bar_eq_of_isNegative`, `klBasis`, `klStructConst`, the length filtration `low`
(`KL/`); `repr_simple_mul`, `repr_eq_tau'`, `structConst_cyclic`, `structConst_symm'`
(`Sharp/Trace.lean`); `le_weight_of_coeff_ne_zero`, `coeff_structConst_longest`,
`length_mul_inv_add_of_forall_length_le` (`Bounds/Bounds.lean`); `mem_of_mem_reduced_word`
(`Bounds/Parabolic.lean`); the datum lemmas `KLData.c_eq`, `h_apply`, `a_eq` (`KL/Cells.lean`).

## Differences from the book

* **Proposition 5.4(a)** (the lowest term of `p_{x,w}` is `v^{L(x)-L(w)}`). The book uses the
  polynomials `r_{x,y}` and the Bruhat order; here the Kazhdan–Lusztig basis is built with the
  length filtration. Only `x = 1` is proved, by three steps: (1) the bar involution is
  triangular for the filtration by the weight `L`, hence `p_{y,w} ≠ 0`, `y ≠ w` imply
  `L(y) < L(w)`; (2) `[T_y] T̄_z ∈ v^{L(y)-L(z)} ℤ[v]`, hence `p_{y,w} ∈ v^{L(y)-L(w)} ℤ[v]`;
  (3) `ind(c_w) = ∑_y p_{y,w} v^{L(y)}` is invariant under `v ↦ v⁻¹`; its coefficient at
  `v^{L(w)}` is `1` by (1), so its coefficient at `v^{-L(w)}` is `1`, and by (2) only `y = 1`
  contributes there.
* **Theorem 6.6(b)** (`T_s c_w = v^{L(s)} c_w` for `sw < w`). Proved without the elements
  `μ^s_{z,w}`: the difference is fixed by the bar involution, its coefficient at `T_y` lies in
  `𝒜_{<0}` for `sy < y` and is `-v^{L(s)}` times the coefficient at `T_{sy}` for `sy > y`.
* **14.13.** The hypothesis P7 is added. The book lists `P̃`, P2, P3, P4, P6, P8, and its
  argument uses the cyclic symmetry `γ_{x,y,z} = γ_{y,z,x}` twice (citing P8).
* **14.7.** The Lean proof uses P6, which follows from P2 and P3 (14.6), to simplify notation.
* **13.8.** The upper bound uses `deg f_{x,y,z} ≤ L(z)` and the fact that no `c_z`, `z ≠ w₀`,
  contains `T_{w₀}`; the lower bound uses that `L(w₀) - 1` is not a bound.

## How the deductions depend on each other

```text
P̃ ──────────────► P4 (14.4)
P1, P3 ─────────► P5 (14.5)
P2, P3 ─────────► P6 (14.6)
P2, P3, P4, P5 ─► P7 (14.7) ─► P8 (14.8)
P̃, P4, P8 ──────► P9 (14.9) ─► P10 (14.10)
P4, P9, P10 ────► P11 (14.11, in Challenge/Cells.lean)
P3, P4, P8 for W; P4, P8 for W_I ─► P12 (14.12)
P̃, P2, P3, P4, P6, P7, P8 ───────► P13 (14.13)
P6, P13 ────────► P14 (14.14)
```

## Checks to keep

* `python3 scripts/check_p1_p15_small_groups.py` evaluates P1–P15, `P̃` and the 13 facts of
  part A on small groups, exactly as they are written in Lean. Run it after any change to
  `LusztigBound/Defs/Cells.lean` or to part A of `Challenge/Deductions.lean`, and keep the script
  in step with them.
* `Challenge/Deductions.lean` may import only `LusztigBound.Defs.*` and Mathlib
  (`scripts/export_formalization.py --check` enforces it).
* `scripts/comparator/run.sh comparator/deductions.json`.
