# Status

Last updated: 2026-11-16.

## Proved and accepted by comparator

`scripts/comparator/run-all.sh` ends, for each of the three configurations, with

```
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

| Configuration | Targets |
| --- | --- |
| `comparator.json` (`Challenge.lean`), 4 targets | `theorem_1_3` (Theorem 1.3), `exists_hecke_algebra` (an algebra with a `HeckeBasis` exists, so Theorem 1.3 is not vacuous), `equation_1_2` (the expansion (1.2)), `nL_isGreatest` (the number `N_L(W)` of Conjecture 1.1 is a well-defined maximum) |
| `comparator.geometry.json` (`ChallengeGeometry.lean`), 29 targets | `lemma_2_2_1`, `lemma_2_2_2`, `lemma_2_2_3`, `lemma_2_3`, `corollary_2_4`, `lemma_2_5`, `lemma_2_6`, `remark_2_9_1`, `remark_2_9_2`, `lemma_2_10`, `lemma_2_11`, `lemma_2_12`, `lemma_2_13`, `lemma_2_14`, `lemma_2_15`, `corollary_2_16`, `theorem_1_4`, `theorem_1_5`, `theorem_3_1`, `section_5_1`, `example_5_3`, `lemma_A_1`, `equation_A_1`, `theorem_B_1`, `lemma_B_2_1`, `lemma_B_2_2`, `lemma_B_2_3`, `lemma_B_3`, `theorem_4_1` |

| `comparator.bounds.json` (`ChallengeBounds.lean`), 11 targets | `nPrime_spec` (`N'(W)` is a well-defined maximum), `theorem_1_3_explicit` (`N'(W) · L_m` is a bound), `degree_le_weight` (`deg f_{x,y,z} ≤ L(y)`), `longest_coefficient` (`f_{w_I,w_I,w_I}` is monic of degree `L(w_I)`), `bound_ge_nL` (every bound is `≥ N_L(W)`), `section_5_nL_le_nPrime` (`N(W) ≤ N'(W)`), `conjecture_1_1_finite` (finite `W`: `N_L(W)` is a bound), `section_5_1_eq` (finite `W`: `N'(W) = N(W)`), `example_5_3_nL` (`N(W) = 6`), `example_5_3_strict` (`N'(W) > N(W)`), `appendix_A_weight` (`L'` is well defined) |

All names are in the namespace `LusztigBound`. The statements in the solution files are the ones
in the challenge files, the proofs use only the axioms `propext`, `Quot.sound`,
`Classical.choice`, and they replay in the Lean kernel. `lake build` has no `sorry` outside the
three challenge files.

The runs were made on macOS with the pass-through `landrun` shim (no sandbox), see `README.md`.

What one has to read to know what is claimed (the trusted files):

- for `Challenge.lean`: `LusztigBound/Defs.lean`, `LusztigBound/DeletionDefs.lean`,
  `LusztigBound/ConjectureDefs.lean`;
- for `ChallengeGeometry.lean`, in addition: the definitions in `LusztigBound/GeomRep.lean`
  (`simpleRoot`, `bil`, `refl`, `rho`, `IsRoot`, `Nonneg`, `Nonpos`, `IsPosRoot`, `IsInversion`,
  `TwoSpherical`, `Dom`), `LusztigBound/TitsConeDefs.lean`, `LusztigBound/ChamberPathDefs.lean`
  and `LusztigBound/Example53Defs.lean`;
- for `ChallengeBounds.lean`: `LusztigBound/Defs.lean`, `LusztigBound/ConjectureDefs.lean`,
  `LusztigBound/BoundDefs.lean` (the number `N'(W)`), `LusztigBound/TitsConeDefs.lean` with the
  definitions in `LusztigBound/GeomRep.lean`, and `LusztigBound/Example53Defs.lean`.

## Lusztig's sharp bound (Conjecture 1.1)

Q. Tang, *Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210 (v1 and v2 have the
same text), claims a proof of Conjecture 1.1: `max deg f_{x,y,z} = N_L(W)`. The paper says it was
developed with an AI system and has not been checked by a referee. Its formalization is in
`LusztigBound/Sharp/` and is **not complete**; none of it is a comparator target yet:

| Part of Tang's paper | State |
| --- | --- |
| §2: Lemma 2.1 (no cancellation), the trace, (2.2), (2.3), the maximum `D` (2.4), Lemma 2.2 | proved (`Sharp/Positive.lean`, `Sharp/Trace.lean`, `Sharp/Reduction.lean`) |
| §6: Lemma 6.1, Lemma 6.2, Proposition 6.3, Lemma 6.4, Lemma 6.5, Proposition 6.6, Lemma 6.7, the final inequality | proved (`Sharp/Longest.lean`, `Sharp/Demazure.lean`, `Sharp/Compression.lean`) |
| Lower bound `D ≥ N_L(W)` | proved (`HeckeBasis.nL_le_of_isBound`) |
| §3: the length formula, continuation cones (3.3), boundaries, Lemma 3.1, (3.4) | proved (`Sharp/Cone.lean`) |
| §4: Lemma 4.1, Lemma 4.2; paths with folds and crossings, the degree is the largest fold weight, the states of a maximal path have the cone of the starting point | proved (`Sharp/Maximal.lean`, `Sharp/Paths.lean`) |
| §4–§5: Lemmas 4.3–4.5, Propositions 4.6, 5.1, Lemmas 5.2, 5.3, Theorem 5.4, Proposition 5.5 | **not formalized** |

What is proved: **if** the least bound `D` satisfies the structural statement of Proposition 5.5
(`HeckeBasis.MinimalStructure D`: a shortest `y` with `deg f_{a,y,y} = D` has the form
`y = u w_J`, with `W_J` finite, `u` length-additive on `W_J` and `u w_J u⁻¹` reduced), **then**
`N_L(W)` is a bound and is the least bound (`HeckeBasis.isLeast_nL_of_minimalStructure`).
Conjecture 1.1 itself is therefore **not** proved here; it will be once `MinimalStructure` is.
The missing part uses results quoted in the paper: Dyer (reflection subgroups), finite subgroups
lie in conjugates of finite standard parabolic subgroups, the subword property and joins in the
weak order.

## Coverage of the paper

`docs/formalization.yaml` lists every numbered item of the paper with its status
(`paperItems`). In short:

| Part of the paper | State |
| --- | --- |
| §1: definitions, Theorem 1.3, (1.2), Theorems 1.4, 1.5 | certified |
| §1.2, §5: the constant `N'_L(W) = N'(W) L_m`; `N'(W)` is a bound for `L = ℓ`; every bound is `≥ N_L(W)`; `N(W) ≤ N'(W)` | certified |
| §1.1: for finite `W`, `N_L(W)` is a bound (quoted from Lusztig, Lemma 13.3) | certified |
| Conjecture 1.1 | stated (`Conjecture_1_1 : Prop`). Certified: `N_L(W)` is a well-defined maximum, every bound is `≥ N_L(W)`, and the conjecture holds for finite `W`. For the general case see “Lusztig's sharp bound” above |
| §2.1–2.2: Lemma 2.2, Lemma 2.3, Corollary 2.4, Lemma 2.5, Lemma 2.6, Definitions 2.7, 2.8, Remark 2.9, Lemmas 2.10–2.13 | certified |
| §2.3: Lemma 2.14, Lemma 2.15, Corollary 2.16 | certified |
| §3: Theorem 3.1 | certified |
| §3: Lemmas 3.3–3.10, Proposition 3.11, Lemmas 3.12–3.14 | proved (`InductionStep.lean`); they are the steps of Theorem 3.1 and are not separate comparator targets |
| §4: Theorem 4.1 (Ramsey), the Ramsey–Gram argument | certified / proved |
| §5.1 (finite type) | certified: `N'(W) ≤ N(W)` and the equality `N'(W) = N(W)` |
| Example 5.3 | certified: an intersecting set with 7 elements, `N(W) = 6`, `N'(W) > N(W)` |
| §5.2, §5.3 (affine type, hyperbolic type of rank 3) | not formalized |
| Appendix A: Lemma A.1, the path (A.1), `L'` is well defined on reflections | certified |
| Appendix B: Theorem B.1, Lemma B.2, Lemma B.3 | certified |
| The **a**-function (title; a consequence quoted in the paper) | not formalized |

Theorem 1.4 has two independent proofs here: through Appendix B (the one used for the certified
`theorem_1_4`) and through §2.3–§3 of the main text
(`exists_isIntersecting_of_isDeletionSequence'` in `Theorem31.lean`).

## Where things are

| Paper | Lean |
| --- | --- |
| §1.1 weight functions, Hecke algebra, bound | `Defs.lean` |
| (1.2), (1.3) | `DeletionDefs.lean`, `Deletion.lean`, `Expansion.lean`; the reduction of §1.2: `Path.lean`, `Hecke.lean` |
| Conjecture 1.1, `N_L(W)`, §5.1 | `ConjectureDefs.lean`, `Conjecture.lean` |
| §2.1 geometric representation, Coxeter relations | `GeomRep.lean` |
| §2.1 root system, `Φ = Φ⁺ ⊔ Φ⁻` | `Roots.lean`, `RootSystem.lean` |
| §2.1–2.2 dual space, hyperplanes, chambers, Tits cone, intersecting sets | `TitsConeDefs.lean` |
| Lemma 2.2, Remark 2.9, `|N(w)| = ℓ(w)` | `Chambers.lean` |
| Lemma 2.3, Corollary 2.4, Lemma 2.5 | `TitsCone.lean`, `Chambers.lean` |
| Lemma 2.6, Theorem 4.1, Theorem 1.5 | `Theorem15.lean`, `Ramsey.lean`, `Gram.lean`, `Intersecting.lean` |
| Lemmas 2.10–2.13 | `Separation.lean` |
| §2.3: notation, Lemmas 2.14, 2.15, Corollary 2.16 | `ChamberPathDefs.lean`, `ChamberPath.lean` |
| §3.1–3.4: construction (3.2), Lemmas 3.3–3.14, Proposition 3.11 | `InductionStep.lean` |
| Theorem 3.1 | `Theorem31.lean` |
| Example 5.3 | `Example53Defs.lean`, `Example53.lean`, `Example53Longest.lean` |
| `N'(W)`, the constant of Theorem 1.3, the lower bound `N_L(W)`, finite `W` | `BoundDefs.lean`, `Bounds.lean` |
| standard parabolic subgroups | `Parabolic.lean` |
| Tang's paper, §2, §3, Lemmas 4.1 and 4.2, §6 | `Sharp/` |
| Appendix A | `Bruhat.lean` |
| Appendix B: Lemmas B.2, B.3, Theorem B.1 | `Dominance.lean`, `TwoSpherical.lean` |
| Theorem 1.4 (via Appendix B), Theorem 1.3 | `Intersecting.lean`, `Main.lean` |
| existence of the Hecke algebra (Lusztig's book, Prop. 3.3; Humphreys §7.1–7.3) | `HeckeExistence.lean` |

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
- The corollary that Lusztig's **a**-function is bounded: it needs the Kazhdan–Lusztig basis
  (existence and uniqueness, Lusztig's Theorem 5.2) and Lusztig's Lemma 13.5.
- Conjecture 1.1 in general: stated; the proof claimed by Tang is half formalized (see above).
- Statements of related conjectures (Xi's question on the **a**-function, Lusztig's P1–P15):
  not stated; they need the Kazhdan–Lusztig basis as well.
