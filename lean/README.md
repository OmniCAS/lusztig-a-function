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

`Challenge.lean` states Theorem 1.3 of the paper:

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
statement of `Challenge.lean` says that one exists:

```lean
theorem LusztigBound.exists_hecke_algebra {B : Type u} {W : Type v} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs) :
    ∃ (H : Type v) (_ : Ring H) (_ : Algebra ℤ[T;T⁻¹] H),
      Nonempty (LusztigBound.HeckeBasis cs L H)
```

`Challenge.lean` also states the expansion (1.2) and that the number `N_L(W)` of Conjecture 1.1
is a well-defined maximum. The definitions these statements depend on are in
`LusztigBound/Defs.lean`, `LusztigBound/DeletionDefs.lean` and
`LusztigBound/ConjectureDefs.lean`.

`ChallengeGeometry.lean` states the rest of the paper in its own wording: the lemmas of §2
(Lemma 2.2 to Corollary 2.16), Theorems 1.4 and 1.5, Theorem 3.1, Theorem 4.1, §5.1,
Example 5.3, Appendix A and Appendix B. `ChallengeBounds.lean` states the facts about the value
of the bound: the constant `N'(W) L_m` of §1.2, the lower bound `N_L(W)`, the finite case, and
`N(W) = 6` in Example 5.3.

`ChallengeSharp.lean` states Conjecture 1.1 (Lusztig's Conjecture 13.4) and its sharp form:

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
checked by comparator (`ChallengeBoundary.lean`); the paper's proofs of them are not formalized.

`ChallengeKL.lean` states what the title of the paper is about: the bar involution, the
Kazhdan–Lusztig basis `c_w` (Lusztig's Theorem 5.2), Lusztig's Lemma 13.5 (a bound for the
`f_{x,y,z}` is a bound for the structure constants `h_{x,y,z}` of the basis `c_w`, and
conversely), and Lusztig's **a**-function: `a(z) ≤ N_L(W)` for all `z`, with equality for some
`z`. The proofs are in `LusztigBound/KL/`.

`LusztigBound/CellDefs.lean` states Lusztig's conjectures P1–P15 (Lusztig's book, Conjectures
14.2) as Lean propositions, together with the cells, the integers `γ_{x,y,z}`, the function `Δ`
and the set `𝒟` they refer to. **P1–P15 are stated, not proved.** `ChallengeCells.lean` checks
that the definitions are sound: the Kazhdan–Lusztig datum the statements speak about exists in
finite rank and is unique.

See `STATUS.md` for the list of the 70 statements checked by comparator, for what is not
formalized, and for how the proofs differ from the papers.

## Layout

| Path | Content |
| --- | --- |
| `Challenge.lean`, `ChallengeGeometry.lean`, `ChallengeBounds.lean`, `ChallengeSharp.lean`, `ChallengeKL.lean`, `ChallengeCells.lean`, `ChallengeBoundary.lean` | the statements, with `sorry` (trusted) |
| `Solution.lean`, `SolutionGeometry.lean`, `SolutionBounds.lean`, `SolutionSharp.lean`, `SolutionKL.lean`, `SolutionCells.lean`, `SolutionBoundary.lean` | the same statements, proved from the development |
| `LusztigBound/Defs.lean` | weight functions, Hecke algebra, bound (trusted) |
| `LusztigBound/DeletionDefs.lean` | deletion sequences, condition (1.3), `ξ_I` (trusted) |
| `LusztigBound/ConjectureDefs.lean` | parabolic subgroups, `N_L(W)`, Conjecture 1.1 (trusted) |
| `LusztigBound/ConeDefs.lean` | continuation cones, boundaries, the canonical simple system of a reflection subgroup (trusted) |
| `LusztigBound/KLDefs.lean` | the involution of `ℤ[v, v⁻¹]`, bar involutions, Kazhdan–Lusztig bases (trusted) |
| `LusztigBound/CellDefs.lean` | the Kazhdan–Lusztig datum, cells, `γ_{x,y,z}`, `Δ`, `𝒟`, and the statements of Lusztig's conjectures P1–P15 (trusted; the conjectures are not proved) |
| `LusztigBound/TitsConeDefs.lean` | dual space, hyperplanes, chambers, Tits cone, intersecting sets (trusted) |
| `LusztigBound/ChamberPathDefs.lean` | the notation `x_n`, `σ_n`, `H_n`, `e_n` of §2.3 (trusted) |
| `LusztigBound/Example53Defs.lean` | the Coxeter matrix of Example 5.3 (trusted) |
| `LusztigBound/BoundDefs.lean` | the number `N'(W)` (trusted) |
| `LusztigBound/GeomRep.lean` | geometric representation, Coxeter relations, roots (its definitions are trusted) |
| `LusztigBound/Path.lean`, `Hecke.lean`, `Deletion.lean`, `Expansion.lean` | §1.2: the expansion (1.2) and the degree bound |
| `LusztigBound/Roots.lean`, `RootSystem.lean` | positivity of roots, inversion sets |
| `LusztigBound/Dominance.lean`, `TwoSpherical.lean` | Appendix B |
| `LusztigBound/Ramsey.lean`, `Gram.lean`, `Theorem15.lean` | §4: Ramsey's theorem, the Gram matrix bound, Lemma 2.6, Theorem 1.5 |
| `LusztigBound/TitsCone.lean`, `Chambers.lean`, `Separation.lean` | §2.1–2.2: Lemmas 2.2–2.13 |
| `LusztigBound/Intersecting.lean` | Theorems 1.4 and 1.5 in the wording of the main text |
| `LusztigBound/ChamberPath.lean` | §2.3: Lemmas 2.14, 2.15, Corollary 2.16 |
| `LusztigBound/InductionStep.lean`, `Theorem31.lean` | §3: the construction (3.2), Lemmas 3.3–3.14, Proposition 3.11, Theorem 3.1 |
| `LusztigBound/Conjecture.lean`, `Example53.lean` | §5.1, Example 5.3 |
| `LusztigBound/Parabolic.lean`, `Bounds.lean`, `Example53Longest.lean` | standard parabolic subgroups; the constant `N'(W) L_m`, the lower bound `N_L(W)`, the finite case; `N(W) = 6` in Example 5.3 |
| `LusztigBound/Sharp/` | Conjecture 1.1 (Lusztig's sharp bound), after Tang: degree calculus, trace, cones and boundaries, paths, fold roots, the boundary roots are simple, parabolic compression; `Sharp/Main.lean` has the theorem |
| `LusztigBound/KL/` | the bar involution, the Kazhdan–Lusztig basis (Lusztig's Theorem 5.2), Lemma 13.5, the **a**-function; `KL/Cells.lean`: the datum behind P1–P15 exists and is unique |
| `LusztigBound/Bruhat.lean` | Appendix A |
| `LusztigBound/Main.lean` | Theorem 1.3 |
| `LusztigBound/HeckeExistence.lean` | existence of the Hecke algebra |
| `comparator.json`, `comparator.geometry.json`, `comparator.bounds.json`, `comparator.sharp.json`, `comparator.kl.json`, `comparator.cells.json`, `comparator.boundary.json`, `scripts/comparator/` | acceptance check with `comparator` |
| `scripts/check_p1_p15_small_groups.py` | a numerical test of the statements P1–P15 on small finite groups (not a proof) |
| `docs/formalization.yaml`, `docs/formalization.json` | registry of the formalized items (see below) |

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
in Lean and is not proved: the conjectures P1–P15), `planned` or `not-planned`. A `stated` item
never lists certified targets.

The check also verifies that the certified targets of the registry are exactly the targets of
the seven comparator configurations. The JSON file (statements and line numbers taken from the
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
scripts/comparator/run-all.sh   # all seven configurations; each prints "Your solution is okay!" on success
scripts/comparator/run.sh comparator.geometry.json   # a single configuration
```

`comparator` sandboxes the build with `landrun` (Linux Landlock). Where `landrun` is not
installed (e.g. macOS), `run.sh` falls back to `scripts/comparator/landrun-passthrough`, which
runs the same checks without a sandbox; that is fine for checking this repository's own files,
not for untrusted solutions.
