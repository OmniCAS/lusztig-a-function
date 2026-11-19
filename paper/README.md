# Paper

*A machine-checked proof of Lusztig's sharp bound for Hecke algebras with unequal parameters.*

A self-contained paper for mathematicians (arXiv math.RT, cross-list cs.LO) about the Lean
formalization in [`../lean`](../lean). It is separate from the website. Sections 1–7 are
ordinary mathematics; everything about Lean is in Section 8 and Appendix A.

Status: **draft.** `main.pdf` (19 pages) is compiled from `main.tex` with Tectonic 0.17.0;
the build has no overfull boxes, no undefined references and no BibTeX warnings. The author
list, addresses and acknowledgements are left empty (see the comments in `main.tex`).

## Files

| File | Content |
| --- | --- |
| `main.tex` | the paper (`amsart`) |
| `refs.bib` | bibliography (BibTeX, style `amsplain`) |
| `main.pdf` | the compiled paper |

## Building

Any LaTeX engine with BibTeX works; the source uses only standard packages.

Packages: `amsart` and `amsplain.bst` (from `amscls`), `amsmath`, `amssymb` (`amsfonts`),
`amsthm`, `mathtools`, `enumitem`, `booktabs`, `longtable` and `array` (from `tools`),
`geometry`, `hyperref` (with `url`), `iftex`; under pdfLaTeX also `fontenc`, `inputenc`,
`lmodern`.

**Tectonic** (the build used for `main.pdf`; a single executable which downloads the packages it
needs on first run and runs BibTeX itself). From this directory:

```bash
~/.local/bin/tectonic main.tex
```

It writes `main.pdf` and nothing else (add `--keep-logs` for `main.log`, `main.blg`; do not
commit those).

**TinyTeX / TeX Live** (pdfLaTeX + BibTeX):

```bash
tlmgr install amscls mathtools enumitem booktabs geometry hyperref
```

```bash
latexmk -pdf main.tex
```

or, without `latexmk`: `pdflatex main`, `bibtex main`, `pdflatex main`, `pdflatex main`.

## What the paper claims, and what it does not

- Conjecture 13.4 of Lusztig (= Conjecture 1.1 of Chen–Hu) has a proof checked in Lean,
  following the preprint of Q. Tang (hexagon:2611.00210, not refereed), with the part leading
  to his Proposition 5.5 replaced by our own argument (Theorem 4.3). The paper does not claim
  that the published literature settles the conjecture.
- Our own results, as the introduction lists them (each "not found" means: search not
  exhaustive, see `projects/11-16-lusztig-a-bound-formalization/reports/11-19-literature-check.md`
  in the workspace):
  1. Theorem 4.3, a shorter proof of Tang's Proposition 5.5 (checked in Lean). The statement is
     Tang's.
  2. Example 7.1: Lusztig's auxiliary statement `P̃` fails for `B_2`, `L = (1, 2)` (computation,
     checked by hand, and checked in Lean: `comparator/counterexampleb2.json`, 5 statements,
     commit c75f8f1). Worded as "this route to P4–P14 is not available in
     general", never as an error of Lusztig. The weaker `P̃_=` fails for `B_3`, `L(t) = 2`,
     `L(s) = L(u) = 1`: checked in Lean (`comparator/counterexampleb3.json`, 6 statements,
     commit f3a39e7). Computation only (two independent programs, not by hand): the number of
     such quadruples (8), `γ = −1` in two of them, the explicit polynomials.
  3. §7.2: the argument of 14.13 uses P7, which is not among its listed hypotheses (still so in
     arXiv:math/0208154v2). The conclusion is not in question.
  4. Proposition 6.1 (local bound), Corollary 6.2 (arbitrary rank) and Proposition 6.8
     (sandwich): checked in Lean (`comparator/extensions.json`, 11 statements, commit e96e474),
     with no statement assuming `S` finite. Theorem 6.5, except the ring of part (d) and two
     small additions in (a) and (c): checked in Lean (`comparator/lowestcell.json`, 5 statements,
     commit 0bdbaea). Proposition 6.3 (Newton polytope): only its key inequality is
     checked (`deletion_weight_le`, `deletion_weight_longest`); the multi-parameter algebra is not
     in Lean, so never write that 6.3 itself is checked. Remark 6.4 (signed weights): the signed
     algebra, its structure constants and the local bound are checked; the reduction of an
     arbitrary non-zero weight is not. Example 6.7 (`f_{x,x,x} = 2ξ³ + ξ` in `Ã_2`): checked.
     Theorem 6.5(d) and Corollary 6.9 (`Λ ⊆ Ω`): proofs in the paper, not formalized. The round
     closed at commit de55c9e: 14 comparator configurations, 130 statements. For `L = ℓ` and affine `W`, 6.8 is contained in Shi's description of the lowest cell.
- Not ours, and said so: boundedness (Chen–Hu, Invent. Math. 2026), the sharp bound (Tang,
  unrefereed), and the lowest two-sided cell (Xi for `L = ℓ`, Xie for general `L`, as recorded in
  Chen–Hu §1.1(4)). Theorem 6.5 is a self-contained proof of that known consequence (Xi's method, nothing new claimed); it does not
  rely on Xie (2017), which we have not read. Example 6.7 (a top coefficient `2` in `Ã_2`) is
  consistent with Xi's description of the lowest cell, and the test of `Ω ⊆ Λ` is evidence only.
- P1–P15 are stated, not proved. Lusztig's deductions 14.4–14.14 are implications.
- No claim of being the first formalization of anything. The introduction says that we know of no
  other proof of the conjecture and no review of Tang's argument, with "our search was not
  exhaustive".

## Open items before submission

Formalization:

1. Rerun the fourteen comparator configurations on Linux with the `landrun` sandbox at a tagged
   commit; Section 8.2 now says that the runs were made on macOS without the sandbox, and
   should be updated after that run.
2. Freeze the line counts of Section 8.4 at the tagged commit.
3. Make the Lean development public, with an archived snapshot; Section 8 gives the
   repository URL (currently private) and should also give the commit.

Literature:

4. Theorem 4.3: Parkinson–Yau was read in full (closest: their Corollary 2.7, Theorem 2.8);
   Dyer–Hohlweg, Hohlweg–Nadeau–Williams and later work on cone types are not yet checked.
5. Xie, J. Algebra 489 (2017): not read (not on arXiv). Section 6.4 cites it only as reported
   by Chen–Hu.
6. Repeat the search for related formalizations (Mathlib, the Lean projects on Coxeter groups
   and Hecke algebras, Isabelle, Coq) just before submission.
7. Check whether Tang's preprint has a newer version or an arXiv number, and cite that.
8. Before posting, ask someone who knows cells with unequal parameters (for instance Geck,
   Bonnafé or Guilhot) to look at Example 7.1 (`P̃`) and §7.2 (14.13). Books not consulted:
   Bonnafé 2017, Geck–Jacon 2011.
9. `Ω ⊆ Λ` is a computation only; Xi (1990) is cited from memory.

Policy (arXiv): generative AI tools are not listed as authors, and significant use must be
reported (arXiv moderation policy). New submitters to mathematics need an endorsement unless
they are authors of an earlier arXiv mathematics paper (arXiv blog, 2025-12-10 and 2026-01-21).

Bibliography: the author attribution of `comparator`; the paper that the repository
`dtubbenhauer/mu` accompanies; journal data for Parkinson–Yau, Guilhot (2008) and Geck (cited as
arXiv); the journal data of Xi (1990).

Decisions for the authors: author list and addresses; acknowledgements; whether to write to
Q. Tang before posting; review of Section 8.6 "How this work was produced" (a factual draft is
in place: AI coding agents wrote the Lean development and the text on the authors'
instructions; the checked statements were verified by the Lean kernel; the authors take
responsibility).
