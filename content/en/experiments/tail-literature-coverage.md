## Question

Do the published optimal-bound theorems (Xi, Shi–Yang, Li–Shi, Zhou) already imply the sandwich property on their respective graph classes? How many of the open tail obligations ([[tail-obligations]]) and how many of the scanned rank-4 classes can they cover?

## Method

1. Reread the four papers: Xi 2012 §1.4(a) and Zhou 2013 §1.2 state explicitly that \(a\le c\) is equivalent to \(\deg f\le c\) ([[a-function-vs-degree]]); all four prove \(\deg f_{x,y,z}\le N(W)\), which via the \(T_{w_I}^2\) argument directly implies the maximal-spherical sandwich. Xi Lemma 2.2, Li–Shi Lemmas 2.7–2.9 and Zhou Lemma 3.1–3.4 (refined after the concept-site review to Lemma 3.1, Corollaries 3.2–3.3, Lemma 3.4) are [[forbidden-prefix-lemmas]] that depend only on the labels of local triples and quadruples and hold in any Coxeter group.
2. A script buckets every open row, incidence and template by graph class: no 2-edge ([[xi-2012-complete-graph]] / [[shi-yang-2016-weighted-complete]]), no 3-edge ([[li-shi-2019-no-three]]), both conditions at once, and mixed (with both 2-edges and 3-edges, where no published theorem applies).
3. For the mixed rows, count the first-step attachment patterns by the labels between the target dihedral core \(\{a,b\}\) and the outside vertex \(r\): only when \((m_{ra},m_{rb})\) is \((2,2)\) or \(\{2,3\}\) is a first-step cancellation (\(p=1\) in Li–Shi Lemma 2.10) not excluded by the published local lemmas.
4. Count the connected rank-4 classes of each layer under the action of \(S_4\) with Burnside's lemma ([[burnside-lemma]], [[rank4-class-counting]]), and compare with the scan totals.

## Scale and parameters

9,924 open rows, 16,428 incidences, 12,155 templates; scan layers from \(\le7\) to 23, 6,270,858 classes in all. The 5 PDFs in a supplementary literature package later provided by the user are each identical (by SHA-256) to existing files; no new literature was added. 2026-10-15.

## Result

- Open rows: 7,984 rows (80.5%) fall into the graph classes without 2-edges or without 3-edges; 1,940 mixed rows / 1,862 templates remain (by type: D1 536, D2 347, D3 15, P1 strict gap 1,002, P0 residual 40).
- First-step patterns of the mixed rows: in 1,356 rows the first step is blocked at every outside vertex by Xi 2.2 / Li–Shi 2.7; 584 rows have an outside vertex attached by \(\{2,3\}\) or \((2,2)\) (the same local configuration as in case (a) of Zhou's rank-3 argument).
- 2,687 of the incidences and 2,205 of the templates are mixed.
- The Burnside counts reproduce all scan totals layer by layer; of the 6,270,858 scanned classes only 295,307 (4.7%) are mixed graphs, which the literature does not cover.

## Conclusions and limitations

- This is a coverage statistic and a planning artifact; it closes no cone-language lemma ([[literature-coverage]]). The covered rows still lack Lean witnesses within the project.
- The coverage relies on published proofs; it is citation, not verification.
- The first-step patterns only control cancellations with \(p=1\); chains with \(p\ge2\) need a separate argument.
- The argument on “parabolic heredity and minimal counterexamples” ([[parabolic-heredity]]), proposed in a discussion on the same day, echoes the conclusion about mixed graphs here; but it was not written into any report, so it is not listed as an experiment entry of its own.

## Reproduction

```bash
cd project
python3 scripts/analyze_tail_literature_coverage_all_outside_v2.py
```

## Sources

- Main project `reports/large-label-tail-literature-coverage-all-outside-v2.md`
- Main project `playground/large-label-tail-literature-coverage-all-outside-v2.json`
- Main project `scripts/analyze_tail_literature_coverage_all_outside_v2.py`, file header
- Main project `progress.md` 2026-10-15, entries two to four
