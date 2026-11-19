# Status

Last updated: 2026-11-19 (signed weights; the weights of deletion sequences; `f_{x,x,x} = 2ξ³ + ξ`
in `Ã₂`; `P̃₌`, the statement `P̃` with `a(z') = a(z)` added, fails for `B₃` with
weights `1, 1, 2`; Lusztig's auxiliary statement `P̃` fails for `B₂` with weights `1, 2`; both by
kernel computations; the top coefficients `Γ(x,y,z)` and the lowest two-sided cell, any
positive weight; extensions: parabolic subgroups are Coxeter systems, the local sharp bound, the
sharp bound in arbitrary rank, the sandwich property; before that: the facts of
Lusztig's book behind P1–P15 and Lusztig's deductions
14.4–14.14; the statements of Tang's Propositions 4.6, 5.1, 5.5 and Theorem 5.4;
the statements of Lusztig's conjectures P1–P15; before that: Conjecture 1.1 proved;
Kazhdan–Lusztig basis and the **a**-function).

## Proved and accepted by comparator

`scripts/comparator/run-all.sh` ends, for each of the fourteen configurations, with

```
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

Last full run: commit `78c19a8` (2026-11-19), all twelve configurations accepted with exactly
these lines, in 7 minutes on the machine used; the exported axioms are `propext`, `Quot.sound`,
`Classical.choice` only. The two configurations added afterwards, `weights.json` and
`affinea2.json`, were run on their own and accepted; no older configuration depends on the files
added with them.

| Configuration | Targets |
| --- | --- |
| `comparator/main.json` (`Challenge/Main.lean`), 4 targets | `theorem_1_3` (Theorem 1.3), `exists_hecke_algebra` (an algebra with a `HeckeBasis` exists, so Theorem 1.3 is not vacuous), `equation_1_2` (the expansion (1.2)), `nL_isGreatest` (the number `N_L(W)` of Conjecture 1.1 is a well-defined maximum) |
| `comparator/geometry.json` (`Challenge/Geometry.lean`), 29 targets | `lemma_2_2_1`, `lemma_2_2_2`, `lemma_2_2_3`, `lemma_2_3`, `corollary_2_4`, `lemma_2_5`, `lemma_2_6`, `remark_2_9_1`, `remark_2_9_2`, `lemma_2_10`, `lemma_2_11`, `lemma_2_12`, `lemma_2_13`, `lemma_2_14`, `lemma_2_15`, `corollary_2_16`, `theorem_1_4`, `theorem_1_5`, `theorem_3_1`, `section_5_1`, `example_5_3`, `lemma_A_1`, `equation_A_1`, `theorem_B_1`, `lemma_B_2_1`, `lemma_B_2_2`, `lemma_B_2_3`, `lemma_B_3`, `theorem_4_1` |

| `comparator/sharp.json` (`Challenge/Sharp.lean`), 4 targets | `conjecture_1_1` (Conjecture 1.1 = Lusztig's Conjecture 13.4: `N_L(W)` is a bound), `sharp_bound` (the same, written out: if `v^n` occurs in `f_{x,y,z}` then `n ≤ N_L(W)`), `sharp_bound_attained` (some `f_{x,x,x}` has the term `v^{N_L(W)}` with coefficient `1`), `sharp_bound_isLeast` (`N_L(W)` is the least bound, i.e. `max deg f_{x,y,z} = N_L(W)`) |
| `comparator/kl.json` (`Challenge/KL.lean`), 9 targets | `bar_involution` (the bar involution exists and is unique), `bar_involution_involutive`, `kl_basis` (Lusztig's Theorem 5.2: the Kazhdan–Lusztig basis exists and is unique), `kl_basis_triangular`, `kl_basis_is_basis`, `lemma_13_5` (a bound for the `f_{x,y,z}` is a bound for the `h_{x,y,z}`), `bound_iff_kl_bound` (and conversely), `a_function_bound` (`deg h_{x,y,z} ≤ N_L(W)`), `a_function` (Lusztig's **a**-function exists, `a(z) ≤ N_L(W)`, and `a(z) = N_L(W)` for some `z`) |
| `comparator/cells.json` (`Challenge/Cells.lean`), 7 targets | `klData_exists_iff` (the Kazhdan–Lusztig datum behind Lusztig's conjectures P1–P15 exists exactly when `(W, S, L)` is bounded), `klData_exists` (it exists in finite rank), `klData_unique` (it is unique), `klData_a_le_nL` (`a(z) ≤ N_L(W)`), `klData_leading_unique` (`Δ(z)` and `n_z` are determined by `z`), `klData_leading_one` (`Δ(1) = 0`, `n_1 = 1`), `p11_of_p4_p9_p10` (Lusztig 14.11: P4, P9 and P10 imply P11). **P1–P15 themselves are not among the targets: they are stated, not proved.** |
| `comparator/boundary.json` (`Challenge/Boundary.lean`), 9 targets | `tang_boundary_simple` (for the element `y` of Tang's paper, `∂C(y) = Π_K` with `K` the right descent set of `y`), `tang_proposition_4_6` (`∂C(y)` is the canonical simple system of a finite reflection subgroup), `tang_proposition_5_1` (`∂C(y) = d Π_J`), `tang_theorem_5_4` (a cone with `∂C = d Π_J` has `∂C = Π_K`, `C = C(w_K)`, and its representatives are `p w_K`), `tang_proposition_5_5` (`y = u w_J`, `C(y) = C(w_J)`, `ℓ(u w_J u⁻¹) = 2ℓ(u) + ℓ(w_J)`), `canonical_simple_system_parabolic` (the canonical simple system of `W_K` is `Π_K`). These are the statements of the paper; the proofs are not the paper's, see below. Also `tang_lemma_4_5` (Lemma 4.5: `N(w) ∩ Ψ⁺_R` is an inversion set of the subgroup `R`), `tang_lemma_5_2` (Lemma 5.2: a common additive right suffix of `q w_J` and the `q s w_J` is a suffix of every element of `q W_J`), `tang_lemma_5_3` (Lemma 5.3, existence part: `q k = p (z k z⁻¹) z` with lengths adding, `z Π_J = Π_K`, `p W_K` without common right descent). |
| `comparator/deductions.json` (`Challenge/Deductions.lean`), 24 targets | Facts of Lusztig's book: `klData_h_inv` (`h_{x,y,z} = h_{y⁻¹,x⁻¹,z⁻¹}`), `klData_le_of_h_ne_zero` (`h_{x,y,z} ≠ 0` implies `z ≤_R x`, `z ≤_L y`), `klData_leL_inv`, `klData_leLR_inv`, `klData_a_one` (`a(1) = 0`), `klData_a_pos`, `klData_a_longest` (`a(w₀) = L(w₀)`, and `a(w) < L(w₀)` otherwise), `klData_a_inv`, `klData_gamma_inv`, `klData_hasLeadingTerms` (`p_{1,z} ≠ 0`), `klData_leading_inv`, `klData_leading_le` (`0 < Δ(z) ≤ L(z)`), `klData_trace` (14.5(a)). Lusztig's deductions: `p4_of_ptilde` (14.4), `p5_of_p1_p3` (14.5), `p6_of_p2_p3` (14.6), `p7_of_p2_p3_p4_p5` (14.7), `p8_of_p7` (14.8), `p9_of_ptilde_p4_p8` (14.9), `p10_of_p9` (14.10), `p12_of_p3_p4_p8` (14.12), `p13_of_ptilde_p2_p3_p4_p6_p7_p8` (14.13, with the hypothesis P7 added), `p14_of_p6_p13` (14.14), `p4_p14_of_p1_p2_p3_ptilde` (all together). **These are implications: their hypotheses, among them P1, P2, P3 and `P̃`, are not proved, and `P̃` fails in general.** |
| `comparator/bounds.json` (`Challenge/Bounds.lean`), 11 targets | `nPrime_spec` (`N'(W)` is a well-defined maximum), `theorem_1_3_explicit` (`N'(W) · L_m` is a bound), `degree_le_weight` (`deg f_{x,y,z} ≤ L(y)`), `longest_coefficient` (`f_{w_I,w_I,w_I}` is monic of degree `L(w_I)`), `bound_ge_nL` (every bound is `≥ N_L(W)`), `section_5_nL_le_nPrime` (`N(W) ≤ N'(W)`), `conjecture_1_1_finite` (finite `W`: `N_L(W)` is a bound), `section_5_1_eq` (finite `W`: `N'(W) = N(W)`), `example_5_3_nL` (`N(W) = 6`), `example_5_3_strict` (`N'(W) > N(W)`), `appendix_A_weight` (`L'` is well defined) |
| `comparator/extensions.json` (`Challenge/Extensions.lean`), 11 targets | `parabolic_coxeterSystem` (a standard parabolic subgroup `W_K` is a Coxeter system for the restricted Coxeter matrix, with the simple reflections `s_k`), `local_bound`, `local_bound_right`, `local_bound_left` (if `x ∈ W_I`, `y ∈ W_J` and `v^n` occurs in `f_{x,y,z}`, then `n ≤ L(w_K)` for a finite `W_K`, `K ⊆ I ∩ J`; and the same for `(y, z)` and `(x, z)`), `isBound_iff_longestWeights_le`, `bounded_iff_bddAbove_longestWeights`, `sharp_bound_isLeast_of_bddAbove`, `klData_exists_iff_bddAbove`, `klData_a_isGreatest` (arbitrary rank: bounded iff the `L(w_I)` are bounded; then `N_L(W)` is the least bound and the greatest value of the **a**-function), `sandwich_of_isBound`, `sandwich` (if `L(w_I)` is a bound, `ℓ(x w_I y) = ℓ(x) + ℓ(w_I) + ℓ(y)` for `x` without right descents and `y` without left descents in `I`; any positive weight). No statement assumes `S` finite. |
| `comparator/lowestcell.json` (`Challenge/LowestCell.lean`), 5 targets | `top_coeff_eq` (`Γ(x,y,z)`, the coefficient of `v^{N_L(W)}` in `h_{x,y,z}`, is that of `f_{x,y,z}`, and `≥ 0`), `top_coeff_symm` (`Γ(x,y,z) = Γ(y,z⁻¹,x⁻¹) = Γ(y⁻¹,x⁻¹,z⁻¹)`), `top_coeff_ne_zero` (`Γ(x,y,z) ≠ 0` implies `a(x) = a(y) = a(z) = N_L(W)`, `x ∼_R z`, `y ∼_L z`, `x ∼_L y⁻¹`), `lowest_left_cell` (the left cell of the longest element `w₀` of a finite `W_J` with `L(w₀) = N_L(W)` is `{x w₀ | x minimal in x W_J}`), `lowest_two_sided_cell` (`w₀ ≤_LR w` for all `w`, and `a(z) = N_L(W)` implies `z ∼_LR w₀`). Any positive weight, any rank. |
| `comparator/counterexampleb2.json` (`Challenge/CounterexampleB2.lean`), 5 targets | For `B₂` (`CoxeterMatrix.B 2`, `s = s₀`, `t = s₁`) with `L(s) = 1`, `L(t) = 2`: `exists_weightFunction_B₂` (such a weight function exists), `nonempty_klData_B₂` (every Hecke algebra of `B₂` has its Kazhdan–Lusztig datum), `aFun_B₂` (the **a**-function on `1, s, t, st, ts, sts, tst, stst` is `0, 1, 2, 2, 2, 2, 3, 6`), `ptilde_witness_B₂` (for `(x, y, z, z') = (sts, st, st, tst)`: `a(z) = 2`, `a(z') = 3`, `γ_{x,y,z⁻¹} = 1`, `z' ←_L z`, and `v^{a(z)}` occurs in no `h_{x',y,z'}`), `not_ptilde_B₂` (`¬ P̃`). For every group `W` with such a Coxeter system, every such `L`, every Hecke algebra and its datum. |
| `comparator/counterexampleb3.json` (`Challenge/CounterexampleB3.lean`), 6 targets | For `B₃` (`CoxeterMatrix.B 3`, `u = s₀`, `s = s₁`, `t = s₂`) with `L(u) = L(s) = 1`, `L(t) = 2`: `exists_weightFunction_B₃` (such a weight function exists), `nonempty_klData_B₃` (every Hecke algebra of `B₃` has its Kazhdan–Lusztig datum), `ptildeEq_of_ptilde` (in any weighted Coxeter group, `P̃` implies `P̃₌`), `aFun_values_B₃` (the **a**-function takes its values in `{0, 1, 2, 3, 6, 7, 12}`), `ptildeEq_witness_B₃` (for `(x, y, z, z') = (stsus, sust, stu, tstu)`: `a(z) = a(z') = 3`, `γ_{x,y,z⁻¹} = 1`, `z' ←_L z`, `z ∼_L z'`, and `h_{x',y,z'} = 0` for every `x'`), `not_ptildeEq_B₃` (`¬ P̃₌`). For every group `W` with such a Coxeter system, every such `L`, every Hecke algebra and its datum. |
| `comparator/weights.json` (`Challenge/Weights.lean`), 5 targets | Signed weights `L'(s) = ε(s) L(s)` (`ε : W →* ℤˣ` a character, `L` a positive weight function; `SignedHeckeBasis`): `exists_signedHeckeBasis` (such a Hecke algebra exists), `signed_structConst` (its structure constants are `ε(x) ε(y) ε(z) f_{x,y,z}`, `f` those for `L`), `signed_local_bound` (the local sharp bound holds for them). Deletion sequences: `deletion_weight_le` (for a reduced word `ω` and a deletion sequence `I` for `(x, ω)`, `∑_{i ∈ I} L(s_i) ≤ L(w_K)` for the longest element of some finite `W_K`), `deletion_weight_longest` (for a reduced word of the longest element `w` of `W_K`, all positions form a deletion sequence, of weight `L(w)`). Any rank. |
| `comparator/affinea2.json` (`Challenge/AffineA2.lean`), 1 target | `affineA2_structConst`: in the affine Weyl group of type `Ã₂` (`affineA2`), with `L = ℓ`, `x = s₀s₁s₀s₂s₀s₁s₀` and `ξ = v - v⁻¹`, `f_{x,x,x} = 2ξ³ + ξ`. |

All names are in the namespace `LusztigBound`. The statements in the solution files are the ones
in the challenge files, the proofs use only the axioms `propext`, `Quot.sound`,
`Classical.choice`, and they replay in the Lean kernel. `lake build` has no `sorry` outside the
fourteen challenge files.

The runs were made on macOS with the pass-through `landrun` shim (no sandbox), see `README.md`.

What one has to read to know what is claimed (the trusted files; all of them are in `Challenge/`
and `LusztigBound/Defs/`, and they import nothing of this repository outside `LusztigBound/Defs/`):

- for `Challenge/Main.lean`: `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Deletion.lean`,
  `LusztigBound/Defs/Conjecture.lean`;
- for `Challenge/Geometry.lean`, in addition: the definitions in `LusztigBound/Defs/GeomRep.lean`
  (`simpleRoot`, `bil`, `refl`, `rho`, `IsRoot`, `Nonneg`, `Nonpos`, `IsPosRoot`, `IsInversion`,
  `TwoSpherical`, `Dom`), `LusztigBound/Defs/TitsCone.lean`, `LusztigBound/Defs/ChamberPath.lean`
  and `LusztigBound/Defs/Example53.lean`;
- for `Challenge/Bounds.lean`: `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Conjecture.lean`,
  `LusztigBound/Defs/Bound.lean` (the number `N'(W)`), `LusztigBound/Defs/TitsCone.lean` with the
  definitions in `LusztigBound/Defs/GeomRep.lean`, and `LusztigBound/Defs/Example53.lean`;
- for `Challenge/Sharp.lean`: `LusztigBound/Defs/Hecke.lean` and `LusztigBound/Defs/Conjecture.lean`
  only;
- for `Challenge/KL.lean`: `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/KL.lean` (the coefficient
  of `T_y` in an element of `H`, the involution of `𝒜`, `𝒜_{<0}`, bar involutions,
  Kazhdan–Lusztig bases) and `LusztigBound/Defs/Conjecture.lean` (for `N_L(W)`);
- for `Challenge/Cells.lean`: `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/KL.lean`,
  `LusztigBound/Defs/Cells.lean` (the Kazhdan–Lusztig datum `KLData`, the integers `γ_{x,y,z}`, the
  leading term of `p_{1,z}`, the set `𝒟`, the preorders `≤_L`, `≤_R`, `≤_LR`, and the statements
  P1–P15 and `P̃`) and `LusztigBound/Defs/Conjecture.lean` (for `N_L(W)`);
- for `Challenge/Boundary.lean`: `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Conjecture.lean`, the
  definitions in `LusztigBound/Defs/GeomRep.lean`, and `LusztigBound/Defs/Cone.lean` (continuation
  cones, boundaries, the positive roots and the canonical simple system of a reflection
  subgroup);
- for `Challenge/Extensions.lean`: `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Conjecture.lean`,
  `LusztigBound/Defs/Parabolic.lean` (the restricted Coxeter matrix `restrictMatrix`) and
  `LusztigBound/Defs/Cells.lean` (the Kazhdan–Lusztig datum);
- for `Challenge/LowestCell.lean`: `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Conjecture.lean`
  and `LusztigBound/Defs/Cells.lean` (the Kazhdan–Lusztig datum, the preorders and cells);
- for `Challenge/CounterexampleB2.lean`: `LusztigBound/Defs/Hecke.lean` and
  `LusztigBound/Defs/Cells.lean` (the Kazhdan–Lusztig datum and `P̃`); the Coxeter matrix of type
  `B₂` is Mathlib's `CoxeterMatrix.B 2`;
- for `Challenge/CounterexampleB3.lean`: `LusztigBound/Defs/Hecke.lean`,
  `LusztigBound/Defs/Cells.lean` (the Kazhdan–Lusztig datum, the preorders and `P̃`) and
  `LusztigBound/Defs/PtildeEq.lean` (`P̃₌`: `P̃` with the hypothesis `a(z') = a(z)` added); the
  Coxeter matrix of type `B₃` is Mathlib's `CoxeterMatrix.B 3`;
- for `Challenge/Weights.lean`: `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Signed.lean`
  (`SignedHeckeBasis`, the Hecke algebra for the weights `ε(s) L(s)`, and its structure
  constants), `LusztigBound/Defs/Deletion.lean` (deletion sequences) and
  `LusztigBound/Defs/Conjecture.lean` (parabolic subgroups, longest elements);
- for `Challenge/AffineA2.lean`: `LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Conjecture.lean`
  (`WeightFunction.ofLength`) and `LusztigBound/Defs/AffineA2.lean` (the Coxeter matrix of type
  `Ã₂`).

## Lusztig's sharp bound (Conjecture 1.1)

Conjecture 1.1 of the paper (Lusztig's Conjecture 13.4) is **proved**: for every positively
weighted Coxeter group of finite rank, `N_L(W)` is a bound, and it is the least bound
(`max deg f_{x,y,z} = N_L(W)`). The four statements of `Challenge/Sharp.lean` are accepted by
comparator. In the library: `HeckeBasis.isLeast_nL`, `HeckeBasis.isBound_nL`,
`conjecture_1_1_holds` (`LusztigBound/Sharp/Main.lean`).

The proof is the one of Q. Tang, *Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210
(v1 and v2 have the same text; the paper says it was developed with an AI system and had not
been checked by a referee), with one part replaced. It uses Theorem 1.3 of Chen–Hu (a bound
exists).

| Part of Tang's paper | Here |
| --- | --- |
| §2: Lemma 2.1 (no cancellation), the trace, (2.2), (2.3), the maximum `D` (2.4), Lemma 2.2 | `Sharp/Positive.lean`, `Sharp/Trace.lean`, `Sharp/Reduction.lean` |
| §3: the length formula, continuation cones (3.3), boundaries, Lemma 3.1, (3.4) | `Sharp/Cone.lean` |
| §4: Lemma 4.1, Lemma 4.2; paths with folds and crossings, the degree is the largest fold weight, the states of a maximal path have the cone of the starting point | `Sharp/Maximal.lean`, `Sharp/Paths.lean` |
| §4: Lemma 4.3, Lemma 4.4 (every boundary root is a fold root) | `Sharp/FoldRoots.lean` |
| §4–§5: Lemma 4.5, Proposition 4.6, Proposition 5.1, Lemmas 5.2, 5.3, Theorem 5.4 | not used in the proof of the sharp bound; replaced by `simple_of_mem_boundary` (`Sharp/Simple.lean`), see below. The *statements* of Proposition 4.6, Proposition 5.1 and Theorem 5.4 are proved from it in `Sharp/Boundary.lean` (the paper's proofs of these three are not formalized). Lemma 4.5 (with the paper's proof), Lemma 5.2 (proved with inversion sets instead of the subword property) and the existence part of Lemma 5.3 (the paper's shortening induction) are proved in `Sharp/TangLemmas.lean`. Not formalized: the assertion of Lemma 5.3 that `z` is the greatest common suffix (the paper uses joins in the weak order). All of these statements are accepted by comparator (`Challenge/Boundary.lean`) |
| Proposition 5.5 | `exists_parabolic_factorization` (`Sharp/Simple.lean`), `HeckeBasis.minimalStructure` (`Sharp/Main.lean`); as stated in the paper, with `C(y) = C(w_J)`: `HeckeBasis.exists_parabolic_factorization_of_minimal` (`Sharp/Boundary.lean`), certified |
| §6: Lemma 6.1, Lemma 6.2, Proposition 6.3, Lemma 6.4, Lemma 6.5, Proposition 6.6, Lemma 6.7, the final inequality | `Sharp/Longest.lean`, `Sharp/Demazure.lean`, `Sharp/Compression.lean` |
| Lower bound `D ≥ N_L(W)` | `HeckeBasis.nL_le_of_isBound` (`Bounds/Bounds.lean`) |

**The replaced part.** Let `y` be the element of the paper (a shortest `y` such that some
`f_{a,y,y}` has the maximal degree `D`), `C = C(y)` its continuation cone and `∂C` the boundary.
The paper shows that `∂C` is the simple system of a finite reflection subgroup (Proposition 4.6,
with Dyer's theory of reflection subgroups), that `∂C = d Π_J` (Proposition 5.1, with the fact
that finite subgroups lie in conjugates of finite parabolic subgroups), and then that
`∂C = Π_K` (Theorem 5.4, with Lemmas 5.2, 5.3: the subword property and joins in the weak
order). Here `∂C ⊆ Π` is proved by a direct induction which uses only Lemma 3.1, Lemma 4.4 and
standard facts on finite parabolic subgroups (longest elements, minimal coset representatives,
opposition):

> A boundary root is `γ = d α_j` with `d ∈ C`. If `d ≠ e`, let `t` be a right descent of `d`,
> `J = {i | d α_i ∈ ∂C}` and `I = J ∪ {t}`. For every `w` with `C(w) = C`, the element `w d` has
> all of `I` as right descents; so `W_I` is finite and `w d = q w_I` with `q` minimal in `q W_I`.
> Put `u = w_I w_J`. For every `η ∈ ∂C` the root `u d⁻¹ η` is positive: otherwise `β = d⁻¹ η` is
> a positive root of `W_I`; by Lemma 4.4 there is `w` with `C(w) = C` and `w η = -α_{t'}`; then
> `q` maps the positive root `-w_I β` of `W_I` to `α_{t'}`, so `-w_I β` is simple, `β` is a
> simple root `α_i` with `i ∈ J`, and `u α_i` is positive. Hence `c = d u⁻¹ ∈ C` by (3.4), and
> `ℓ(y c) = ℓ(y) + ℓ(c)` gives `ℓ(c) = ℓ(d) - ℓ(u) < ℓ(d)`. Finally `γ = c (u α_j)` and `u α_j`
> is a simple root; induct on `ℓ(d)`.

With `∂C ⊆ Π`, Proposition 5.5 follows as in the paper: `J` is the right descent set of `y`,
`u = y w_J`, and `u⁻¹ ∈ C` by (3.4).

**The statements of the replaced part** (`Sharp/Boundary.lean`, `Challenge/Boundary.lean`). From
`∂C(y) ⊆ Π` one gets `∂C(y) = Π_K`, `K` the right descent set of `y` (if `i` is a right descent
of `y`, take `c = s_i` in the definition of the boundary). Hence:

- Proposition 5.1 (`∂C(y) = d Π_J`) holds with `d = e`;
- Proposition 4.6: the reflection subgroup generated by the `r_γ`, `γ ∈ ∂C(y)`, is `W_K`, which
  is finite, and the canonical simple system of `W_K` is `Π_K`. The canonical simple system of a
  subgroup `R` is defined as in Dyer's work, as the set of the `β ∈ Ψ⁺_R` with
  `N(r_β) ∩ Ψ⁺_R = {β}` (`canonicalSimpleSystem` in `Defs/Cone.lean`); Dyer's theorem that `R`
  is a Coxeter group is not needed for the statement and is not formalized;
- Theorem 5.4 is about an arbitrary cone with `∂C = d Π_J`, so it does not follow from the
  result on `y`. It is proved by the same induction on `ℓ(d)`, which is simpler here because all
  boundary roots are known (`simple_of_boundary_eq`); then `C = C(w_K)` and the factorization of
  the representatives follow from (3.4).

So for this part of the paper Lean confirms the statements, not the paper's proofs.

Other differences from Tang's paper: "positive fold polynomials" are replaced by the weaker
property "zero or with positive leading coefficient" (`PosLead`); the compression of §6 is done
on coefficients, without the matrices `λ_W`, `V`, `V*` indexed by `W`.

## The Kazhdan–Lusztig basis and the **a**-function

The abstract of the paper says that Lusztig's **a**-function is bounded; the paper quotes this
from Lusztig's book (it follows from a bound by Lemma 13.5). This is formalized in
`LusztigBound/KL/`, after G. Lusztig, *Hecke algebras with unequal parameters*, and the nine
statements of `Challenge/KL.lean` are accepted by comparator.

| Lusztig's book | Here |
| --- | --- |
| 3.2, 4.1: `T_w` is invertible; the bar involution `¯ : H → H` (semilinear, `T̄_s = T_s⁻¹`) exists, is unique and is an involution | `KL/Bar.lean` (`HeckeBasis.bar`, `isBar_bar`, `eq_bar_of_isBar`, `bar_bar`) |
| Theorem 5.2: for each `w` there is a unique `c_w` with `c̄_w = c_w`, `c_w ≡ T_w` mod `H_{<0}`; `c_w = T_w + ∑_{ℓ(y)<ℓ(w)} p_{y,w} T_y` | `KL/Basis.lean` (`kl`, `isKL_kl`, `eq_kl_of_isKL`) |
| the `c_w` form a basis; `h_{x,y,z}` | `KL/AFunction.lean` (`klBasis`, `klStructConst`) |
| Lemma 13.5(b): a bound `N` gives `deg h_{x,y,z} ≤ N`; and conversely | `degLE_klStructConst`, `isBound_of_degLE_klStructConst` |
| 13.6: the **a**-function; `a(z) ≤ N` | `aFun`, `aFun_le` |
| with Conjecture 1.1: `a(z) ≤ N_L(W)`, and `max_z a(z) = N_L(W)` | `aFun_le_nL`, `exists_aFun_eq_nL` |

Differences from the book: the Bruhat order is not used. Triangularity is expressed with the
filtration `H_{<n}` (the span of the `T_y` with `ℓ(y) < n`), so Theorem 5.2(a) is stated with
`ℓ(y) < ℓ(w)` instead of `y < w`. The existence of `c_w` does not go through the elements
`r_{y,w}`: if `x ∈ H_{<n}` and `x̄ = -x`, then `x = y - ȳ` with `y ∈ H_{<n} ∩ H_{<0}` (peel off the
terms of greatest length), and `c_w = T_w + y` for `x = T̄_w - T_w`. The bound `a(z) ≤ N_L(W)` is,
for `L = ℓ`, the one asked for by Xi; it uses the proof of Conjecture 1.1 above.

A remark on the statements: comparator compares the elaborated statements of the challenge and
the solution, and an application `hb.basis.repr h y` elaborates with a different `EquivLike`
instance when more of Mathlib is imported. So the coefficient of `T_y` in `h` is a definition of
the trusted file (`HeckeBasis.stdCoeff`), elaborated once.

## Lusztig's conjectures P1–P15: statements, the facts behind them, Lusztig's deductions

`LusztigBound/Defs/Cells.lean` states Lusztig's conjectures P1–P15 (G. Lusztig, *Hecke algebras
with unequal parameters*, Conjectures 14.2) and the auxiliary statement `P̃` of 14.3 as Lean
propositions. **They are not proved here.** What is proved, and accepted by comparator, is
that the definitions are sound (`Challenge/Cells.lean`, seven statements), the facts of the
book on which the statements rest, and Lusztig's deductions 14.4–14.14
(`Challenge/Deductions.lean`, 24 statements; see below).

| Lusztig's book | Here |
| --- | --- |
| 4.1, 5.2, 13.1, 13.2, 13.6: bar involution, `c_w`, `h_{x,y,z}`, boundedness, the **a**-function | the structure `KLData hb` (`Defs/Cells.lean`); it exists exactly when `(W, S, L)` is bounded, in particular in finite rank, and it is unique (`KL/Cells.lean`: `HeckeBasis.klData`, `nonempty_klData_iff`, `nonempty_klData`, `KLData.eq`) |
| 13.6(c): `γ_{x,y,z}` | `KLData.gamma` |
| 5.3, 14.1: `p_{y,w}`, `Δ(z)`, `n_z`, the set `𝒟` | `KLData.p`, the relation `KLData.IsLeading z d n` ("`Δ(z) = d` and `n_z = n`"), `KLData.distinguished`; `IsLeading.unique`, `isLeading_one` |
| 8.1: `←_L`, `←_R`, `≤_L`, `≤_R`, `≤_LR`, `∼_L`, `∼_R`, `∼_LR` | `KLData.arrowL`, `arrowR`, `leL`, `leR`, `leLR`, `eqvL`, `eqvR`, `eqvLR` |
| Conjectures 14.2: P1–P15 | `KLData.P1`, …, `KLData.P15`; all of them: `KLData.P1_P15`, `Conjectures_14_2 cs L` |
| 14.3: `P̃` | `KLData.Ptilde` |
| 14.11: P4, P9, P10 imply P11 | `KLData.P11_of_P4_P9_P10` |
| 14.4–14.10, 14.12–14.14 | `KL/Deductions.lean`, `KL/ParabolicSub.lean` (see below) |

How the statements are written.

- The statements are of the form "for every `D : KLData hb`". Since the datum exists and is
  unique for a bounded `(W, S, L)`, they are statements about `(W, S, L)`; for an unbounded
  `(W, S, L)` they are empty, in accordance with Lusztig's assumption in §14.
- `Δ(z)` and `n_z` are given by a relation, not by functions, so that the statements do not
  depend on `p_{1,z} ≠ 0`. This fact (Lusztig 5.4) is proved: `KLData.hasLeadingTerms`.
- P12 speaks of a parabolic subgroup `W_I`. It is written with a second Coxeter system
  `(W', S')` and an injective homomorphism `W' → W` mapping `S'` into `S`, with the weight
  function `L' = L ∘ ι`.
- P15 is an identity in `ℤ[v, v⁻¹, v', v'⁻¹]`. It is written as the family of identities in
  `ℤ[v, v⁻¹]` between the coefficients of `v'^m`, `m ∈ ℤ`.

What is known: for `L = ℓ` (and in the quasisplit case) P1–P15 hold for every bounded `W`
(Lusztig, §15 and §16, using the positivity proved by Elias and Williamson), hence for every
Coxeter group of finite rank by Theorem 1.3. For general weights they are open in general.
Lusztig's 14.4–14.14 deduce P4–P14 from P1, P2, P3 and `P̃` without positivity; these
deductions are formalized (next paragraph).

**The facts and the deductions (accepted by comparator).** `Challenge/Deductions.lean` has 24
statements: 13 facts of Lusztig's book on which P1–P15 rest, and the 11 deductions 14.4–14.14.
The proofs are in `LusztigBound/KL/`:

| File | Content (Lusztig) |
| --- | --- |
| `Inverse.lean` | the antiautomorphism `T_w ↦ T_{w⁻¹}` (3.4), `c_w ↦ c_{w⁻¹}` (5.6), `h_{x,y,z} = h_{y⁻¹,x⁻¹,z⁻¹}` (13.1(e)), `a(z⁻¹) = a(z)`, `γ_{x,y,z} = γ_{y⁻¹,x⁻¹,z⁻¹}` (13.9), `≤_L` and `≤_R` under inversion (8.1) |
| `Ideals.lean` | `c_s = T_s + v^{-L(s)}` (5.5), `T_s c_w = v^{L(s)} c_w` for `sw < w` (6.6(b)), the left ideals of Lemma 8.2 and 13.1(d), one half of Lemma 8.4, `a(1) = 0` and `a(z) ≥ L(s)` (13.7) |
| `TraceKL.lean` | the trace congruence 14.5(a) |
| `Leading.lean` | `p_{y,w} ∈ v^{L(y)-L(w)} ℤ[v]`, and the coefficient of `v^{-L(w)}` in `p_{1,w}` is `1` (5.4(a) for `x = 1`); so `p_{1,z} ≠ 0` and `0 < Δ(z) ≤ L(z)` (14.1) |
| `AValues.lean` | finite `W`: `a(w₀) = L(w₀)` and `a(w) < L(w₀)` for `w ≠ w₀` (13.8) |
| `Deductions.lean` | 14.4, 14.5, 14.6, 14.7, 14.8, 14.9, 14.10, 14.13, 14.14 and their conjunction |
| `ParabolicSub.lean` | parabolic subgroups: `ℓ` is preserved, the embedding `H' → H` maps `c'_y` to `c_{ι(y)}` (9.10(d)), `h_{ι(x),ι(y),ι(z)} = h'_{x,y,z}`; 14.12 |

Three points differ from the book.

- The Kazhdan–Lusztig basis is constructed here with the length filtration, without the Bruhat
  order and the polynomials `r_{x,y}`. So Proposition 5.4(a) is proved in another way, and only
  for `x = 1`: the bar involution is triangular for the filtration by the weight `L`; the
  coefficients of `T̄_z` have valuation `≥ L(y) - L(z)`; and the homomorphism `T_w ↦ v^{L(w)}`
  commutes with the bar involutions, so `∑_y p_{y,w} v^{L(y)}` is symmetric under `v ↦ v⁻¹`.
  Theorem 6.6(b) is proved without the elements `μ^s_{z,w}`, by the uniqueness argument of
  Theorem 5.2.
- 14.13 has the additional hypothesis P7. The book lists `P̃`, P2, P3, P4, P6, P8; its argument
  passes from `γ_{x⁻¹,x,d} ≠ 0` to `γ_{x,d,x⁻¹} ≠ 0` and from `γ_{u,d,x'⁻¹} ≠ 0` to
  `γ_{x'⁻¹,u,d} ≠ 0`, which is the cyclic symmetry P7 (the text cites P8 at these two places).
  The conjunction of 14.4–14.14 is not affected, P7 being available there.
- In 14.7 the Lean proof uses P6 (a consequence of P2 and P3 by 14.6) to write the leading
  coefficient of `h_{·,·,d}`, `d ∈ 𝒟`, as `γ_{·,·,d}`.

These are implications. Their hypotheses (`P̃`, P1, P2, P3) are not proved, and `P̃` fails in
general (below), so they say nothing about P4–P14 where `P̃` fails. The 13 facts were also
evaluated on small groups as they are written in Lean (script below).

`P̃` is an auxiliary statement, proved by Lusztig in the split case. It is not one of the
conjectures and it fails in general: for `B₂` with `L(s) = 1`, `L(t) = 2` (a quasisplit case,
where P1–P15 hold) the quadruple `(x, y, z, z') = (sts, st, st, tst)` is a counterexample; see
the docstring of `KLData.Ptilde`. This was found with the script below, checked by hand, and is
proved in Lean (`Challenge/CounterexampleB2.lean`, see the section on it below). Even the weaker
statement `P̃₌`, with the hypothesis `a(z') = a(z)` added, fails: for `B₃` with weights `1, 1, 2`
(`Challenge/CounterexampleB3.lean`). A
brief search found no record of it in the literature (Geck's paper on dihedral groups with
unequal parameters, arXiv:0711.2522, proves P1–P14 by other criteria and, as far as we read it,
does not use `P̃`); the search was not exhaustive. So the deduction of P4–P14 from P1, P2, P3 and `P̃` is not a general
route.

A test of the statements. `scripts/check_p1_p15_small_groups.py` computes the Kazhdan–Lusztig
basis of small finite groups (types `A₁`, `A₁ × A₁`, `A₂`, `A₃`, `B₂`, `B₃`, `I₂(5)`, `G₂`, with
equal and unequal weights; about two minutes) and evaluates P1–P15 as they are written in
`Defs/Cells.lean`: they hold in all cases, and four deliberately wrong variants (P4 with the
inequality reversed, `γ_{x,y,z} = γ_{y,x,z}`, P8 without the inverses, P15 without the
hypothesis `a(w) = a(y)`) fail in every non-commutative case. This is not a proof: no
mis-statement was found on these groups, and the results agree with what is known there.

## Extensions: parabolic subgroups, the local bound, arbitrary rank, the sandwich property

Results of this project beyond the papers (`LusztigBound/Extensions/`, `Challenge/Extensions.lean`,
eleven statements, accepted by comparator). None of them assumes that `S` is finite.

- `Extensions/Parabolic.lean`: a standard parabolic subgroup `W_K` (any `K ⊆ S`) is a Coxeter system
  for the restricted Coxeter matrix (`parabolicSystem`). The map `W(M|_K) → W`, `s_k ↦ s_k`, is
  injective because the geometric representation of `W(M|_K)` is the restriction of that of `W` to
  the span of the `α_k` (`rho_incl_embV`) and both are faithful; its image is `W_K`. Lengths agree
  (`length_coe`), and the structure constants of `H` for `a, b ∈ W_K` are those of the Hecke algebra
  of `W_K` (`structConst_coe`, `structConst_eq_zero_of_notMem`), through the embedding of
  `KL/ParabolicSub.lean` (its universe was generalised for this).
- `Extensions/LocalBound.lean`:
  - the local sharp bound: write `x = x¹ x₂`, `y = y₁ y²` with `x₂, y₁ ∈ W_{K₀}`,
    `K₀ = supp x ∩ supp y`; then `T_x T_y = ∑_u f_{x₂,y₁,u} T_{x¹ u y²}` with distinct `x¹ u y²`, and
    Lusztig's sharp bound for the finite-rank Coxeter system `W_{K₀}` applies;
  - arbitrary rank: `N` is a bound iff `L(w_I) ≤ N` for every finite `W_I`
    (`isBound_iff_longestWeights_le`), hence the least bound is `sup L(w_I)` when this is finite, and
    the **a**-function attains it (`exists_aFun_eq_of_isLeast`, the old proof without `[Finite B]`);
  - the sandwich property for any positive weight: `f_{xw,wy,z} = ∑_{u ∈ W_I} f_{w,w,u} f_{xu,y,z}`
    without cancellation; if `ℓ(xw·y) < ℓ(xw) + ℓ(y)`, some `f_{xw,y,z}` has a term of degree `≥ 1`
    (`exists_coeff_pos_of_length_lt`), so `f_{xw,wy,z}` has degree `> L(w_I)`;
  - for the next batch (the lowest two-sided cell): if `N` is a bound, the coefficients of `v^N` in
    `h_{x,y,z}` and `f_{x,y,z}` agree (`coeff_klStructConst_eq`; not a comparator target).

## The top coefficients and the lowest two-sided cell

`LusztigBound/Extensions/LowestCell.lean`, `Challenge/LowestCell.lean` (five statements, accepted by
comparator), for any positive weight and any rank. With `N = N_L(W)` and `Γ(x,y,z)` the
coefficient of `v^N` in `h_{x,y,z}`: `Γ(x,y,z)` is the coefficient of `v^N` in `f_{x,y,z}` and is
`≥ 0`; it is invariant under `(x,y,z) ↦ (y,z⁻¹,x⁻¹)` and `(y⁻¹,x⁻¹,z⁻¹)`; if it is non-zero, then
`a(x) = a(y) = a(z) = N`, `x ∼_R z`, `y ∼_L z`, `x ∼_L y⁻¹`. For the longest element `w₀` of a
finite `W_J` with `L(w₀) = N`: the left cell of `w₀` is `{x w₀ | x minimal in x W_J}`, `w₀ ≤_LR w`
for every `w` (so the two-sided cell of `w₀` is the lowest one), and every `z` with `a(z) = N` lies
in it. For `L = ℓ` these are Xi's Theorem 1.5 and Corollary 1.6, which assume the sharp bound;
Chen–Hu report that Xie generalized them to general weights. The proof follows Xi's argument
with general `L`. Facts supplied for it: `c_s c_w = c_{sw} + (lower terms)` for `sw > w`, hence
`ab ≤_L b` and `ab ≤_R a` when `ℓ(ab) = ℓ(a) + ℓ(b)`; `x ≤_L y` implies `R(y) ⊆ R(x)` (Lusztig
8.6). Not formalized: whether `{z | a(z) = N}` is the whole lowest cell, and Xi's description of it
(Remark 1.8, open in general).

## The counterexamples to `P̃` (`B₂`) and `P̃₌` (`B₃`)

`LusztigBound/Compute/`, `Challenge/CounterexampleB2.lean` (five statements, accepted by
comparator). The proof is a finite computation done by the Lean kernel (`decide +kernel`; no
extra axiom). The machinery is generic and takes tables as parameters (`Compute/Tables.lean`,
`Compute/Hecke.lean`); only the statement that the tables describe `W` is specific to `B₂`
(`Compute/B2.lean`, `realizes`):

- the group: the eight elements are given by the words `1, s, t, st, ts, sts, tst, stst`; the
  table of left multiplication by `s` and `t` is checked by 16 identities in `W` (two of them use
  the braid relation `stst = tsts`), so these elements exhaust `W`; their images in the dihedral
  group of order 8 are distinct, so they are distinct; the lengths are computed layer by layer
  from `ℓ(w) ≤ k + 1 ⟺ ℓ(w) ≤ k or ℓ(sw) ≤ k for some s`;
- the Hecke algebra: elements are lists of integer monomials `c v^k X_w`, read with `X_w = T_w` or
  `X_w = c_w`; the list operation for left multiplication by `T_s` is proved correct from the two
  defining relations of `HeckeBasis` alone, so it applies to every Hecke algebra of `(W, S, L)`;
- the Kazhdan–Lusztig basis: each `c_w` is given as an expression in `c_s`, `c_t` with
  bar-invariant coefficients (`c_{tst} = c_t c_s c_t - (v + v⁻¹) c_t`,
  `c_{stst} = c_s c_t c_s c_t - (v + v⁻¹) c_s c_t`, and products for the others); it is
  bar-invariant without computation, the kernel checks `≡ T_w` modulo `H_{<0}`, and the uniqueness
  of the Kazhdan–Lusztig basis does the rest; the 16 products `c_s c_w`, `c_t c_w` are checked in
  the standard basis;
- the 64 products `c_x c_y` are then computed in the Kazhdan–Lusztig basis, and the coefficients
  of the `h_{x,y,z}` are read off by the linear independence of that basis.

Kernel time on the machine used: the 64 products about 0.1 s, the Kazhdan–Lusztig elements and
the 16 checks about 0.15 s, the lengths under 0.01 s.

`B₃` with `L(s₀) = L(s₁) = 1`, `L(s₂) = 2` (`Compute/B3.lean`, `Compute/B3Checks.lean`, data in
`Compute/B3Data.lean`, generated by `scripts/compute/gen_tables.py B3 1,1,2`; six statements,
accepted by comparator). The kernel does not share the results of repeated subcomputations, so
for the 48 elements every intermediate result is given as data and checked locally:

- the group: the geometric representation is faithful (`rho_injective`), and in the basis
  `α₀, α₁, √2 α₂` of the simple roots its matrices are integral (`Compute/B3Rep.lean`, `χ_gen`:
  the images of the 9 pairs (simple reflection, basis vector), with `2cos(π/3) = 1`,
  `2cos(π/4) = √2`); so the representation `ψ` of `W` by these integer matrices is faithful, and
  the identities in `W` (left multiplication by the simple reflections, the words of `x`, `y`,
  `z`, `z'`) are decided on integer matrices; lengths are checked by a local criterion
  (`len 1 = 0`, `len (sw) ≤ len w + 1`, each `w ≠ 1` has a descent);
- the Kazhdan–Lusztig basis: the expansions of the 48 `c_w` in the standard basis are data; each
  is checked to be `≡ T_w` modulo `H_{<0}` and to satisfy `c_w = c_s c_{w'} - ∑ μ_z c_z` with
  coefficients fixed by `v ↦ v⁻¹`, which gives bar-invariance by induction; the 72 products
  `c_s c_w` with `sw > w` are checked in the standard basis (those with `sw < w` are Lusztig's
  `c_s c_w = (v^{L(s)} + v^{-L(s)}) c_w`);
- the products: all 2304 products `c_x c_y` are data, each checked against
  `c_w c_y = c_s (c_{w'} c_y) - ∑ μ_z c_z c_y`; the coefficients of the `h_{x,y,z}` and the values
  of the **a**-function are read off them; `z ≤_L z'` and `z' ≤_L z` are chains of arrows read
  off the `c_s c_w`.

Kernel time on the machine used: the 2304 product checks 44.6 s, the Kazhdan–Lusztig elements
7.3 s, the bound on the degrees 3.6 s, the rest under 2 s (57 s in all; `Compute/B3Checks.lean`
builds in about a minute).

## Signed weights, deletion sequences, and an example in `Ã₂`

`Challenge/Weights.lean` and `Challenge/AffineA2.lean` (six statements, accepted by comparator).

- Signed weights (`Extensions/Signed.lean`). For a character `ε : W → {±1}`, `ε(w) T_w` turns a
  Hecke basis for the weights `ε(s) L(s)` into one for `L`, and conversely; the structure
  constants do not depend on the algebra (`HeckeBasis.structConst_eq`, from (1.2)). So the
  structure constants for `ε L` are `ε(x) ε(y) ε(z) f_{x,y,z}`, and the local sharp bound holds
  for them. Zero weights are not covered; that every integer-valued weight with nonzero values
  on `S` is of the form `ε L` is not formalized.
- Deletion sequences (`Extensions/DeletionWeight.lean`). By (1.2), `f_{x,y,z_I}` is the sum of the
  `ξ_{I'}` over the deletion sequences `I'` with `z_{I'} = z_I`; each `ξ_{I'}` is monic of degree
  the weight of `I'`, so there is no cancellation, and the local sharp bound gives
  `∑_{i ∈ I} L(s_i) ≤ L(w_K)`. The index set of (1.2) does not depend on `L`; for all positive
  `L` this is the support-function form of the inclusion of Newton polytopes for the
  multiparameter structure constants (the translation to multiparameter Hecke algebras is not
  formalized).
- `Ã₂` (`Compute/AffineA2.lean`). The geometric representation of `Ã₂` has integer matrices in the
  basis of simple roots and is faithful (`rho_injective`), so equality and right descents
  (`isRightDescent_iff_nonpos`) are decided on integer vectors. By (1.2), `f_{x,x,x}` is the sum
  of the `ξ_I` over the deletion sequences `I` of the 7 positions with `z_I = x`; the kernel finds
  them among the 128 subsets: `{3}`, `{0, 3, 6}`, `{2, 3, 4}`, so `f_{x,x,x} = ξ + 2ξ³`. Kernel
  time about 0.3 s.

## Coverage of the paper

`docs/formalization.yaml` lists every numbered item of the paper with its status
(`paperItems`). In short:

| Part of the paper | State |
| --- | --- |
| §1: definitions, Theorem 1.3, (1.2), Theorems 1.4, 1.5 | certified |
| §1.2, §5: the constant `N'_L(W) = N'(W) L_m`; `N'(W)` is a bound for `L = ℓ`; every bound is `≥ N_L(W)`; `N(W) ≤ N'(W)` | certified |
| §1.1: for finite `W`, `N_L(W)` is a bound (quoted from Lusztig, Lemma 13.3) | certified |
| Conjecture 1.1 | certified (`conjecture_1_1`, with `sharp_bound`, `sharp_bound_attained`, `sharp_bound_isLeast`): `N_L(W)` is a bound and is the least bound. The proof follows Tang's paper, see “Lusztig's sharp bound” above. Also certified: `N_L(W)` is a well-defined maximum, every bound is `≥ N_L(W)`, the case of finite `W` |
| §2.1–2.2: Lemma 2.2, Lemma 2.3, Corollary 2.4, Lemma 2.5, Lemma 2.6, Definitions 2.7, 2.8, Remark 2.9, Lemmas 2.10–2.13 | certified |
| §2.3: Lemma 2.14, Lemma 2.15, Corollary 2.16 | certified |
| §3: Theorem 3.1 | certified |
| §3: Lemmas 3.3–3.10, Proposition 3.11, Lemmas 3.12–3.14 | proved (`Geometry/InductionStep.lean`); they are the steps of Theorem 3.1 and are not separate comparator targets |
| §4: Theorem 4.1 (Ramsey), the Ramsey–Gram argument | certified / proved |
| §5.1 (finite type) | certified: `N'(W) ≤ N(W)` and the equality `N'(W) = N(W)` |
| Example 5.3 | certified: an intersecting set with 7 elements, `N(W) = 6`, `N'(W) > N(W)` |
| §5.2, §5.3 (affine type, hyperbolic type of rank 3) | not formalized |
| Appendix A: Lemma A.1, the path (A.1), `L'` is well defined on reflections | certified |
| Appendix B: Theorem B.1, Lemma B.2, Lemma B.3 | certified |
| The **a**-function (title; a consequence quoted in the paper) | certified: the Kazhdan–Lusztig basis, Lusztig's Lemma 13.5, `a(z) ≤ N_L(W)` and `max_z a(z) = N_L(W)`; see “The Kazhdan–Lusztig basis and the **a**-function” above |

Theorem 1.4 has two independent proofs here: through Appendix B (the one used for the certified
`theorem_1_4`) and through §2.3–§3 of the main text
(`exists_isIntersecting_of_isDeletionSequence'` in `Geometry/Theorem31.lean`).

## Where things are

| Paper | Lean |
| --- | --- |
| §1.1 weight functions, Hecke algebra, bound | `Defs/Hecke.lean` |
| (1.2), (1.3) | `Defs/Deletion.lean`, `Reduction/Deletion.lean`, `Reduction/Expansion.lean`; the reduction of §1.2: `Reduction/Path.lean`, `Reduction/Hecke.lean` |
| Conjecture 1.1, `N_L(W)`, §5.1 | `Defs/Conjecture.lean`, `Bounds/Conjecture.lean` |
| §2.1 geometric representation, Coxeter relations | `Defs/GeomRep.lean` |
| §2.1 root system, `Φ = Φ⁺ ⊔ Φ⁻` | `Roots/Basic.lean`, `Roots/RootSystem.lean` |
| §2.1–2.2 dual space, hyperplanes, chambers, Tits cone, intersecting sets | `Defs/TitsCone.lean` |
| Lemma 2.2, Remark 2.9, `|N(w)| = ℓ(w)` | `Geometry/Chambers.lean` |
| Lemma 2.3, Corollary 2.4, Lemma 2.5 | `Geometry/TitsCone.lean`, `Geometry/Chambers.lean` |
| Lemma 2.6, Theorem 4.1, Theorem 1.5 | `Ramsey/Theorem15.lean`, `Ramsey/Ramsey.lean`, `Ramsey/Gram.lean`, `Geometry/Intersecting.lean` |
| Lemmas 2.10–2.13 | `Geometry/Separation.lean` |
| §2.3: notation, Lemmas 2.14, 2.15, Corollary 2.16 | `Defs/ChamberPath.lean`, `Geometry/ChamberPath.lean` |
| §3.1–3.4: construction (3.2), Lemmas 3.3–3.14, Proposition 3.11 | `Geometry/InductionStep.lean` |
| Theorem 3.1 | `Geometry/Theorem31.lean` |
| Example 5.3 | `Defs/Example53.lean`, `Bounds/Example53.lean`, `Bounds/Example53Longest.lean` |
| `N'(W)`, the constant of Theorem 1.3, the lower bound `N_L(W)`, finite `W` | `Defs/Bound.lean`, `Bounds/Bounds.lean` |
| standard parabolic subgroups | `Bounds/Parabolic.lean` |
| Tang's paper (Conjecture 1.1): §2, §3, Lemmas 4.1–4.4, Proposition 5.5, §6; the statements of Propositions 4.6, 5.1 and Theorem 5.4 | `Sharp/`, `Defs/Cone.lean` (cones, boundaries, canonical simple systems) |
| minimal coset representatives, lengths with `w_I`, opposition | `Sharp/ParabolicLength.lean` |
| bar involution, Kazhdan–Lusztig basis, Lusztig's Lemma 13.5, **a**-function | `Defs/KL.lean`, `KL/` |
| Lusztig's book §8.1, §13.6, §14.1–14.3: cells, `γ`, `Δ`, `𝒟`, the statements P1–P15 and `P̃` | `Defs/Cells.lean` (statements), `KL/Cells.lean` (the datum exists and is unique) |
| Lusztig's book 3.4, 5.4–5.6, 6.6(b), 8.2, 8.4, 9.10(d), 13.1, 13.7–13.9, 14.4–14.14 | `KL/Inverse.lean`, `KL/Ideals.lean`, `KL/TraceKL.lean`, `KL/Leading.lean`, `KL/AValues.lean`, `KL/Deductions.lean`, `KL/ParabolicSub.lean` |
| Appendix A | `Geometry/Bruhat.lean` |
| Appendix B: Lemmas B.2, B.3, Theorem B.1 | `Roots/Dominance.lean`, `Roots/TwoSpherical.lean` |
| Theorem 1.4 (via Appendix B), Theorem 1.3 | `Geometry/Intersecting.lean`, `Bounds/Main.lean` |
| existence of the Hecke algebra (Lusztig's book, Prop. 3.3; Humphreys §7.1–7.3) | `Reduction/HeckeExistence.lean` |

## Differences from the paper

- **Numbering.** Positions of a word are numbered from `0`, a deletion sequence is a finite set
  `I` of positions, and `u s < u` (Bruhat order, `s` simple) is written `ℓ(u s) < ℓ(u)`.
- **Bruhat order.** Appendix A only compares elements that differ by a reflection, where the
  Bruhat order is the comparison of lengths. The statements are written with lengths, and no
  general Bruhat order is defined.
- **Chambers as points.** In §2.3–§3 each chamber `wC` is represented by the point `w c₀`, where
  `c₀ ∈ C` takes the value `1` on every simple root. "`H_γ` separates `uC` and `wC`" becomes a
  sign condition on two real numbers; the certified statements are phrased with chambers
  (`Separates`, `SameSide`) and translated by `separates_chamber_iff_pt`.
- **§3.** The construction (3.2) and the layers `𝔄_i` are defined as in the paper. The sequence
  `P_0, …, P_i` of §3.4 is an inductive predicate (`Chain`). Lemma 3.13 is proved by a direct
  computation instead of the codimension argument.
- **Appendix B.** Theorem B.1 is proved for deletion paths; the set `𝒜 = 𝒜₀ ⊔ 𝒜₁ ⊔ ⋯` is defined
  as a closure (`Reach`) and the induction on the layer index is replaced by an invariant
  (`StayInv`). Lemma B.2(2), quoted in the paper from Brink–Howlett and Fu, is proved directly
  in both directions.
- **Lemma 2.3 and Lemma 2.5** are cited in the paper (Krammer; Björner–Brenti). Here the
  interior of the Tits cone is described directly: `f ∈ U°` iff only finitely many positive
  roots are `≤ 0` on `f` (`mem_titsConeInterior_iff`). Lemma 2.5 follows without using that the
  dihedral group is finite.
- **Theorem 1.3** is stated for every algebra with a basis `T_w` satisfying the two
  multiplication rules (`HeckeBasis`), not for one fixed construction. Existence of such an
  algebra is proved separately (`exists_heckeBasis`).
- **`N_L(W)`.** "Longest element of `W_I`" is the predicate `IsLongest` (in `W_I`, of maximal
  length), so the definition does not depend on the uniqueness of the longest element.

## Not formalized

- §5.2 and §5.3 (affine type; hyperbolic type of rank 3). The paper itself omits details there;
  the arguments need affine Weyl groups and plane hyperbolic geometry.
- Lusztig's conjectures P1–P15 (Lusztig's book, §14): stated in `LusztigBound/Defs/Cells.lean`,
  not proved; see the section on P1–P15 above. Lusztig's deductions 14.4–14.14 are proved, but
  their hypotheses `P̃`, P1, P2, P3 are not; in the split case these need the positivity of the
  `h_{x,y,z}` and `p_{y,w}`.
