# Paper draft

*A machine-checked proof of Lusztig's sharp bound for Hecke algebras with unequal parameters*:
a draft of a paper on the Lean formalization in [`../lean`](../lean). It is a formalization
paper with mathematical by-products (arXiv math.RT, cross-listed to cs.LO).

Status: **first draft, not compiled, not for circulation.** Authors, the account of how the
work was produced, and acknowledgements are placeholders.

## Files

| File | Content |
| --- | --- |
| `main.tex` | the paper (amsart) |
| `refs.bib` | bibliography; entries whose `note` says "check" are not verified |

Build (needs a TeX distribution):

```bash
latexmk -pdf main.tex
```

## What the paper claims, and what it does not

- Conjecture 13.4 of Lusztig (= Conjecture 1.1 of Chen–Hu) is proved in Lean, following the
  preprint of Q. Tang (hexagon:2611.00210, not refereed), with the part leading to his
  Proposition 5.5 replaced by our own argument (Theorem 4.3 of the draft). The paper does not
  claim that the published literature settles the conjecture.
- P1–P15 are stated, not proved. Lusztig's deductions 14.4–14.14 are implications.
- No claim of being the first formalization of anything.

## Open items before submission

Checks of the mathematics:

1. Theorem 4.3 (the boundary roots are simple): search the literature on cone types
   (Parkinson–Yau; Dyer–Hohlweg; Hohlweg–Nadeau–Williams; gates of cone types) for an
   equivalent statement.
2. Proposition 6.3 (Newton polytopes): write the proof in full.
3. Corollary 6.4 (lowest two-sided cell): read Xie, J. Algebra 489 (2017), and state the
   corollary as his Theorem 2.1 gives it (the title of that paper concerns complete graphs).
4. The `A_2` example after Proposition 6.1.

Formalization:

5. Rerun the eight comparator configurations on Linux with the `landrun` sandbox at a tagged
   commit (the runs so far were on macOS without the sandbox); quote that run.
6. Decide whether to formalize the consequences of Section 6 (local bound, arbitrary rank)
   before submission.
7. Freeze the line counts at the tagged commit.

Literature and policy:

8. Repeat the search for related formalizations (Mathlib, the Lean projects on Coxeter groups
   and Hecke algebras, Isabelle, Coq) just before submission.
9. Check whether Tang's preprint has a newer version or an arXiv number, and cite that.
10. The `B_2` example where Lusztig's auxiliary statement `P̃` fails is left out of this paper;
    it goes with the planned paper on P1–P15, after a literature check.
11. arXiv: generative AI tools are not listed as authors, and significant use must be reported
    (arXiv moderation policy). New submitters to mathematics need an endorsement unless they
    are authors of an earlier arXiv mathematics paper (arXiv blog, 2025-12-10 and 2026-01-21).
12. Make the Lean development public, with an archived snapshot, before the paper is posted.

Decisions for the authors: author list; whether to write to Q. Tang before posting; the text
of the section "How this work was produced".
