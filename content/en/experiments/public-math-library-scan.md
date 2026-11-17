## Question

In a public collection of mathematical research and formalization results (this page does not disclose the repository's identity), are there already results related to the boundedness of Lusztig's a-function, Conjecture 13.4 or the Chen–Hu paper? Is there formalization that can be reused?

## Method

Shallow-clone the repository and run case-insensitive keyword searches (lusztig, a-function, cell, unequal parameter, 2503.06432, coxeter, Hecke, etc.) over the TeX of all manuscript directories, `CONTENTS.md` and the Lean library; judge by hand, hit by hit, whether each is relevant.

## Scale and parameters

749 manuscript directories, 131,918 text files; repository HEAD `1581d4cb` (2026-10-12), Apache-2.0. 2026-10-15.

## Result

- Nothing about the a-function, the boundedness property, Conjecture 13.4, cells, Hecke algebras with unequal parameters or Chen–Hu; the hits for “a-function” and “Chen…Hu” are all false positives, and the hits for “Hecke algebra” almost all concern Hecke algebras in the number-theoretic sense.
- Adjacent topics: Family 168 (combinatorial invariance of equal-parameter [[kl-polynomials]], with Lean) and Family 254 (\(K(\pi,1)\) for Artin groups and intersections of parabolic subgroups).
- What can be reused is its Lean library (based on Mathlib, Lean 4.34.1): the KL directory has 34 files, 42,948 lines, 0 `sorry`, and contains the Tits representation, positive roots, the root criterion for length decrease, length-additive decompositions, the one-parameter [[hecke-algebra]] (\(H_s^2=1+aH_s\)), the bar involution, Bruhat / Dyer paths; there are also `IsSpherical` and the longest elements of parabolic subgroups.
- GitHub issues / PRs were not searched because the API returned 403.

## Conclusions and limitations

- A negative result for the research question itself, and a positive lead for formalization: if [[lean-tail-skeleton]] is connected to Mathlib in the future, this Coxeter / Hecke infrastructure can be reused.
- The Lean library has only the one-parameter Hecke algebra; the unequal-parameter part would have to be built separately.
- A Feishu version of the report was also made and sent to the user (the document link is in the main project's `progress.md`).

## Reproduction

No project script; the search record is kept in the main project's internal archive. The search used a temporary clone, which was not kept in the workspace. This page does not provide public downloads of the clone directory or of the search record.

## Sources

- The main project's report on connections with the library of formalized mathematics (2026-10-15, internal archive)
- The main project's search record for the library of formalized mathematics (2026-10-15, internal archive)
- Main project `progress.md` 2026-10-15, the records of the connection survey and of the document delivery
