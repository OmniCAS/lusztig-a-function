# Paper

*A machine-checked proof of Lusztig's sharp bound for Hecke algebras with unequal parameters.*

A self-contained paper for mathematicians (arXiv math.RT, cross-list cs.LO) about the Lean
formalization in [`../lean`](../lean). It is separate from the website. Sections 1–7 are
ordinary mathematics; everything about Lean is in Section 8 and Appendix A.

Status: **draft, not yet compiled** (no TeX engine on the machine where it was written).
Authors, the account of how the work was produced, and acknowledgements are placeholders.

## Files

| File | Content |
| --- | --- |
| `main.tex` | the paper (`amsart`) |
| `refs.bib` | bibliography (BibTeX, style `amsplain`); entries whose `note` says "check" are not verified |

## Building

Any LaTeX engine with BibTeX works; the source is plain pdfLaTeX (`inputenc` utf8, `fontenc` T1)
and uses only standard packages.

Packages: `amsart` and `amsplain.bst` (from `amscls`), `amsmath`, `amssymb` (`amsfonts`),
`amsthm`, `mathtools`, `enumitem`, `booktabs`, `longtable` (from `tools`), `geometry`,
`hyperref`, `fontenc`, `inputenc`.

**Tectonic** (single executable; downloads the packages it needs on first run and runs BibTeX
itself):

```bash
tectonic main.tex
```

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
- Section 6 (consequences) is proved in the paper and not formalized. Its Theorem 6.5
  (top-degree coefficients, lowest two-sided cell) is Xi's argument carried over to arbitrary
  positive weights; it does not rely on Xie (2017).
- P1–P15 are stated, not proved. Lusztig's deductions 14.4–14.14 are implications.
- No claim of being the first formalization of anything.

## Open items before submission

Formalization:

1. Rerun the eight comparator configurations on Linux with the `landrun` sandbox at a tagged
   commit (the runs so far were on macOS without the sandbox); quote that run in Section 8.2.
2. Freeze the line counts of Section 8.4 at the tagged commit.
3. Make the Lean development public, with an archived snapshot, and put the URL and commit in
   Section 8.

Literature:

4. Theorem 4.3: Parkinson–Yau was read in full (closest: their Corollary 2.7, Theorem 2.8);
   Dyer–Hohlweg, Hohlweg–Nadeau–Williams and later work on cone types are not yet checked.
5. Xie, J. Algebra 489 (2017): not read (not on arXiv). Section 6.4 cites it only as reported
   by Chen–Hu.
6. Repeat the search for related formalizations (Mathlib, the Lean projects on Coxeter groups
   and Hecke algebras, Isabelle, Coq) just before submission.
7. Check whether Tang's preprint has a newer version or an arXiv number, and cite that.
8. The `B_2` example where Lusztig's auxiliary statement `P̃` fails is left out of this paper;
   it goes with the planned paper on P1–P15.

Policy (arXiv): generative AI tools are not listed as authors, and significant use must be
reported (arXiv moderation policy). New submitters to mathematics need an endorsement unless
they are authors of an earlier arXiv mathematics paper (arXiv blog, 2025-12-10 and 2026-01-21).

Decisions for the authors: author list; whether to write to Q. Tang before posting; the text
of Section 8.6 "How this work was produced".
