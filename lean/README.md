# Lean formalization

This directory is a Lean 4 project (a Lake package) inside the
[lusztig-a-function](https://github.com/OmniCAS/lusztig-a-function) repository; the website at the
repository root shows it next to the paper. Run the commands below from this directory
(`cd lean`).

It formalizes

> Xiaoyu Chen, Hongsheng Hu, *Boundedness of Lusztig's **a**-function for Coxeter groups of
> finite rank*, [arXiv:2503.06432v10](https://arxiv.org/abs/2503.06432v10)
> (Invent. Math., 2026, doi:10.1007/s00222-026-01453-1).

and proves Conjecture 1.1 of that paper (Lusztig's Conjecture 13.4: the bound `N_L(W)`),
following

> Qiyue Tang, *Lusztig's sharp bound for Hecke algebras*, hexagon:2611.00210.

Toolchain: Lean `v4.35.0`, Mathlib `v4.35.0`.

## Main statement

`Challenge/Main.lean` states Theorem 1.3 of the paper:

```lean
theorem LusztigBound.theorem_1_3 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) :
    ∃ N : ℕ, ∀ (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
      (hb : LusztigBound.HeckeBasis cs L H), hb.IsBound N
```

i.e. for a positively weighted Coxeter group `(W, S, L)` of finite rank there is `N` such that
`v^{-N} f_{x,y,z} ∈ ℤ[v⁻¹]` for all structure constants of the Hecke algebra
(`T_x T_y = ∑ f_{x,y,z} T_z`). Here `HeckeBasis cs L H` says that the `ℤ[v, v⁻¹]`-algebra `H`
has a basis `T_w` (`w ∈ W`) with `T_w T_{w'} = T_{ww'}` when `ℓ(ww') = ℓ(w) + ℓ(w')` and
`T_s² = (v^{L(s)} - v^{-L(s)}) T_s + T_e`. The theorem is stated for every such `H`; a second
statement of `Challenge/Main.lean` says that one exists:

```lean
theorem LusztigBound.exists_hecke_algebra {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) :
    ∃ (H : Type v) (_ : Ring H) (_ : Algebra ℤ[T;T⁻¹] H),
      Nonempty (LusztigBound.HeckeBasis cs L H)
```

`Challenge/Main.lean` also states the expansion (1.2) and that the number `N_L(W)` of Conjecture 1.1
is a well-defined maximum. The definitions these statements depend on are in
`LusztigBound/Defs/Hecke.lean`, `LusztigBound/Defs/Deletion.lean` and
`LusztigBound/Defs/Conjecture.lean`.

`Challenge/Geometry.lean` states the rest of the paper in its own wording: the lemmas of §2
(Lemma 2.2 to Corollary 2.16), Theorems 1.4 and 1.5, Theorem 3.1, Theorem 4.1, §5.1,
Example 5.3, Appendix A and Appendix B. `Challenge/Bounds.lean` states the facts about the value
of the bound: the constant `N'(W) L_m` of §1.2, the lower bound `N_L(W)`, the finite case, and
`N(W) = 6` in Example 5.3.

`Challenge/Sharp.lean` states Conjecture 1.1 (Lusztig's Conjecture 13.4) and its sharp form:

```lean
theorem LusztigBound.conjecture_1_1 {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
    [Finite B] (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) :
    LusztigBound.Conjecture_1_1.{u, v, w} cs L

theorem LusztigBound.sharp_bound_isLeast {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} [Finite B] (cs : CoxeterSystem M W)
    (L : LusztigBound.WeightFunction cs) (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]
    (hb : LusztigBound.HeckeBasis cs L H) :
    IsLeast {N : ℕ | hb.IsBound N} (LusztigBound.nL cs L)
```

i.e. `N_L(W) = max_I L(w_I)` (over the `I ⊆ S` with `W_I` finite) is a bound for the degrees of
the `f_{x,y,z}`, and it is the least one. The proof is in `LusztigBound/Sharp/`. It follows
Tang's paper, except that Proposition 5.5 is reached by a direct induction instead of
Lemma 4.5, Propositions 4.6, 5.1, Lemmas 5.2, 5.3 and Theorem 5.4; see `STATUS.md`. The
statements of Propositions 4.6, 5.1, 5.5 and Theorem 5.4 are proved from that induction and
checked by comparator (`Challenge/Boundary.lean`); the paper's proofs of them are not formalized.
The paper's general Lemmas 4.5, 5.2 and the existence part of 5.3 are proved and checked as well
(`Sharp/TangLemmas.lean`).

`Challenge/KL.lean` states what the title of the paper is about: the bar involution, the
Kazhdan–Lusztig basis `c_w` (Lusztig's Theorem 5.2), Lusztig's Lemma 13.5 (a bound for the
`f_{x,y,z}` is a bound for the structure constants `h_{x,y,z}` of the basis `c_w`, and
conversely), and Lusztig's **a**-function: `a(z) ≤ N_L(W)` for all `z`, with equality for some
`z`. The proofs are in `LusztigBound/KL/`.

`LusztigBound/Defs/Cells.lean` states Lusztig's conjectures P1–P15 (Lusztig's book, Conjectures
14.2) as Lean propositions, together with the cells, the integers `γ_{x,y,z}`, the function `Δ`
and the set `𝒟` they refer to. **P1–P15 are stated, not proved.** `Challenge/Cells.lean` checks
that the definitions are sound: the Kazhdan–Lusztig datum the statements speak about exists in
finite rank and is unique. `Challenge/Deductions.lean` has the facts of Lusztig's book on which
the statements rest (symmetry under inversion, Lemma 8.2, the trace congruence 14.5(a),
`p_{1,z} ≠ 0`, Propositions 13.7 and 13.8) and Lusztig's deductions 14.4–14.14: `P̃`, P1, P2 and
P3 imply P4–P14. These are implications between conjectures, and the auxiliary statement `P̃`
fails for some unequal weights; they do not prove P4–P14. `Challenge/CounterexampleB2.lean`
proves that `P̃` fails for `B₂` with weights `1, 2`, and `Challenge/CounterexampleB3.lean` that
even `P̃₌` (with the hypothesis `a(z') = a(z)` added) fails for `B₃` with weights `1, 1, 2`, by
computations done in the Lean kernel. `Challenge/Weights.lean` has signed weights and the weights
of deletion sequences, and `Challenge/AffineA2.lean` a structure constant of `Ã₂`.

`Challenge/Extensions.lean` has extensions proved here, in arbitrary rank: standard parabolic
subgroups are Coxeter systems; the local sharp bound `deg f_{x,y,z} ≤ N_L(W_{supp x ∩ supp y})`;
`(W, S, L)` is bounded iff the `L(w_I)` are bounded, and then `N_L(W)` is the least bound and the
greatest value of the **a**-function; the sandwich property `ℓ(x w_I y) = ℓ(x) + ℓ(w_I) + ℓ(y)`.

`Challenge/LowestCell.lean` has the top coefficients of the `h_{x,y,z}` and the lowest two-sided
cell for any positive weight: the cell of the longest element `w₀` of a finite `W_J` with
`L(w₀) = N_L(W)` is the lowest two-sided cell and contains every `z` with `a(z) = N_L(W)`.

See `STATUS.md` for the list of the 130 statements checked by comparator, for what is not
formalized, and for how the proofs differ from the papers.

## Layout

What is claimed is in two places: the statements in `Challenge/` and the definitions they refer
to in `LusztigBound/Defs/`. Everything else is the development that proves them.

| Path | Content |
| --- | --- |
| `Challenge/` | the statements checked by comparator, with `sorry` (trusted). `Main.lean`: Theorem 1.3, existence of the Hecke algebra, (1.2), `N_L(W)`. `Geometry.lean`: §2–§5 and the appendices. `Bounds.lean`: the value of the bound. `Sharp.lean`: Conjecture 1.1. `Boundary.lean`: Tang's Propositions 4.6, 5.1, 5.5 and Theorem 5.4. `KL.lean`: the Kazhdan–Lusztig basis and the **a**-function. `Cells.lean`: the datum behind Lusztig's conjectures P1–P15. `Deductions.lean`: the facts of Lusztig's book behind P1–P15 and Lusztig's deductions 14.4–14.14. `Extensions.lean`, `LowestCell.lean`: extensions proved here. `CounterexampleB2.lean`: `P̃` fails for `B₂` with weights `1, 2`. `CounterexampleB3.lean`: `P̃₌` fails for `B₃` with weights `1, 1, 2`. `Weights.lean`: signed weights, the weights of deletion sequences. `AffineA2.lean`: `f_{x,x,x} = 2ξ³ + ξ` in `Ã₂` |
| `Solution/` | the same statements, file by file, proved from the development |
| `comparator/` | one comparator configuration for each pair `Challenge/X.lean`, `Solution/X.lean` (`comparator/x.json`) |
| `LusztigBound/Defs/` | the trusted definitions. `Hecke.lean`: weight functions, Hecke algebra, bound. `Deletion.lean`: deletion sequences, condition (1.3), `ξ_I`. `Conjecture.lean`: parabolic subgroups, `N_L(W)`, Conjecture 1.1. `GeomRep.lean`: geometric representation, Coxeter relations, roots (its definitions are trusted). `TitsCone.lean`: dual space, hyperplanes, chambers, Tits cone, intersecting sets. `ChamberPath.lean`: the notation of §2.3. `Bound.lean`: the number `N'(W)`. `Example53.lean`: the Coxeter matrix of Example 5.3. `Cone.lean`: continuation cones, boundaries, canonical simple systems. `KL.lean`: bar involutions, Kazhdan–Lusztig bases. `Cells.lean`: the Kazhdan–Lusztig datum, cells, `γ_{x,y,z}`, `Δ`, `𝒟`, and the statements of Lusztig's conjectures P1–P15 (not proved). `Parabolic.lean`: the restricted Coxeter matrix of a standard parabolic subgroup. `PtildeEq.lean`: `P̃₌`, the statement `P̃` with the hypothesis `a(z') = a(z)` added. `Signed.lean`: Hecke algebras for the weights `ε(s) L(s)`. `AffineA2.lean`: the Coxeter matrix of type `Ã₂` |
| `LusztigBound/Reduction/` | §1.2: paths, deletion sequences, the expansion (1.2) and the degree bound (`Path.lean`, `Hecke.lean`, `Deletion.lean`, `Expansion.lean`); existence of the Hecke algebra (`HeckeExistence.lean`) |
| `LusztigBound/Roots/` | §2.1: positivity of roots, inversion sets (`Basic.lean`, `RootSystem.lean`); Appendix B (`Dominance.lean`, `TwoSpherical.lean`) |
| `LusztigBound/Ramsey/` | §4: Ramsey's theorem, the Gram matrix bound, Lemma 2.6, Theorem 1.5 (`Ramsey.lean`, `Gram.lean`, `Theorem15.lean`) |
| `LusztigBound/Geometry/` | §2.1–2.2: Lemmas 2.2–2.13 (`TitsCone.lean`, `Chambers.lean`, `Separation.lean`); Theorems 1.4 and 1.5 in the wording of the main text (`Intersecting.lean`); §2.3 (`ChamberPath.lean`); §3: the construction (3.2), Lemmas 3.3–3.14, Proposition 3.11, Theorem 3.1 (`InductionStep.lean`, `Theorem31.lean`); Appendix A (`Bruhat.lean`) |
| `LusztigBound/Bounds/` | Theorem 1.3 (`Main.lean`); §5.1 and Example 5.3 (`Conjecture.lean`, `Example53.lean`); standard parabolic subgroups, the constant `N'(W) L_m`, the lower bound `N_L(W)`, the finite case, `N(W) = 6` in Example 5.3 (`Parabolic.lean`, `Bounds.lean`, `Example53Longest.lean`) |
| `LusztigBound/Sharp/` | Conjecture 1.1 (Lusztig's sharp bound), after Tang: degree calculus, trace, cones and boundaries, paths, fold roots, the boundary roots are simple, parabolic compression; `Main.lean` has the theorem; `Boundary.lean` has the statements of Tang's Propositions 4.6, 5.1, 5.5 and Theorem 5.4 |
| `LusztigBound/KL/` | the bar involution, the Kazhdan–Lusztig basis (Lusztig's Theorem 5.2), Lemma 13.5, the **a**-function; `Cells.lean`: the datum behind P1–P15 exists and is unique; `Inverse.lean`, `Ideals.lean`, `TraceKL.lean`, `Leading.lean`, `AValues.lean`: facts of Lusztig's book (the antiautomorphism `T_w ↦ T_{w⁻¹}`, `T_s c_w`, Lemma 8.2, the trace congruence, the leading term of `p_{1,z}`, values of the **a**-function); `Deductions.lean`, `ParabolicSub.lean`: Lusztig's deductions 14.4–14.14 |
| `LusztigBound/Extensions/` | extensions proved here: `Parabolic.lean` (standard parabolic subgroups are Coxeter systems; their Hecke algebras), `LocalBound.lean` (the local sharp bound, arbitrary rank, the sandwich property, the top coefficients of `h` and `f`), `LowestCell.lean` (the top coefficients `Γ` and the lowest two-sided cell), `Signed.lean` (signed weights), `DeletionWeight.lean` (the weights of deletion sequences) |
| `LusztigBound/Compute/` | finite Coxeter groups and their Hecke algebras by tables, evaluated by the kernel: `Tables.lean` (the computable part), `Hecke.lean` (correctness, generic in the tables), `B2.lean` (`B₂` with weights `1, 2`: the **a**-function, the failure of `P̃`), `Mat3.lean` (`3 × 3` integer matrices), `B3Rep.lean` (the geometric representation of `B₃` by integer matrices, faithful), `B3Data.lean` (generated tables of `B₃`), `B3Checks.lean` (their kernel checks), `B3.lean` (`B₃` with weights `1, 1, 2`: the failure of `P̃₌`), `AffineA2.lean` (`Ã₂` by integer vectors: `f_{x,x,x} = 2ξ³ + ξ`) |
| `scripts/comparator/` | acceptance check with `comparator` |
| `scripts/compute/gen_tables.py` | generates the tables of `Compute/B3Data.lean` (a certificate, checked by the kernel; not trusted) |
| `scripts/check_p1_p15_small_groups.py` | a numerical test of the statements P1–P15 on small finite groups (not a proof) |
| `docs/formalization.yaml`, `docs/formalization.json` | registry of the formalized items (see below) |
| `docs/layout-mapping.json` | old path → new path for the files moved on 2026-11-17 |
| `docs/deductions-plan.md` | how the statements of `Challenge/Deductions.lean` were proved: files, dependencies, differences from the book |

The files in `Challenge/` and in `LusztigBound/Defs/` import nothing of this repository outside
`LusztigBound/Defs/`; `scripts/export_formalization.py --check` verifies this.

`docs/formalization.yaml` is a registry: for each formalized item the paper reference, the Lean
declarations, the status, a short account of the proof, the items it uses, and links to the
concept pages of the site (`content/registry.yaml` at the repository root). It also
contains an inventory of all numbered items of the paper (`paperItems`). Update it together
with the Lean files and run

```bash
python3 scripts/export_formalization.py          # writes docs/formalization.json
python3 scripts/export_formalization.py --check  # fails if the registry and the sources disagree
```

An item has the status `proved` (proved in Lean, no `sorry`), `stated` (the statement is written
in Lean and is not proved: the conjectures P1–P15 and `P̃`), `planned` or `not-planned`. A `stated` item
never lists certified targets.

The check also verifies that the certified targets of the registry are exactly the targets of
the fourteen comparator configurations. The JSON file (statements and line numbers taken from the
sources) is what the site's formalization pages display; the site reads it from here, and its
`npm run check:formalization` checks the line numbers against the sources.

## Build

```bash
lake exe cache get
lake build
```

## Acceptance check (comparator)

The statements count as proved only when
[comparator](https://github.com/leanprover/comparator) accepts each solution file against its
challenge file: same statements, no axioms beyond `propext`, `Quot.sound`, `Classical.choice`,
and the proofs replay in the Lean kernel.

```bash
scripts/comparator/setup.sh     # once: builds comparator + lean4export at the toolchain tag into .tools/
scripts/comparator/run-all.sh   # all fourteen configurations; each prints "Your solution is okay!" on success
scripts/comparator/run.sh comparator/geometry.json   # a single configuration
```

`comparator` sandboxes the build with `landrun` (Linux Landlock). Where `landrun` is not
installed (e.g. macOS), `run.sh` falls back to `scripts/comparator/landrun-passthrough`, which
runs the same checks without a sandbox; that is fine for checking this repository's own files,
not for untrusted solutions.
