## Question

Before Chen–Hu, in which cases had the optimal bound \(\deg f_{x,y,z}\le N_L(W)\) already been proved? Which steps of these proofs carry over? Why do they not cover [[example-5-3]]?

## Method

- Import and analyse, paper by paper, the five classes of historical results, [[lusztig-1985-affine]], [[zhou-2013-rank-three]], [[xi-2012-complete-graph]], [[shi-yang-2016-weighted-complete]], [[li-shi-2019-no-three]]; together with Chen–Hu, write them up as library entries with five-dimensional tags (paper, cases covered, parameters, conclusion, proof method).
- Compare across the papers the common skeleton and the assumptions at which each one fails, and compute the exact weighted spherical budget for Example 5.3.

## Scale and parameters

5 historical papers + the main Chen–Hu paper (7 library entries in all, including Parkinson–Yau); 3 new PDFs (Lusztig 1985, Shi–Yang 2016, Li–Shi 2019).

## Result

| Known case | Controlling mechanism | Why it does not cover Example 5.3 |
|---|---|---|
| affine Weyl groups | finitely many root directions | the target is not affine |
| rank 3 | classification of descent sets on three generators | the target has rank 4 |
| complete graphs (equal parameters / positive weights) | dihedral factors | the target contains commuting edges with label 2 |
| all \(m_{st}\ne3\) (positive weights) | chain / cycle budget of admissible triples | the target has two edges with label 3 |

- Common ground: keep the realizable multiplication paths and assign each contribution of positive degree to some finite spherical factor, so that the total contribution does not exceed the weight of its longest element. Chen–Hu relax paths to pairwise intersecting walls, which lets them handle all finite ranks but loses optimality.
- Example 5.3 has both an \(I_2(6)\) core and an \(A_3\) core containing two 3-edges, with \(N_L(W)=\max\{3a+3b,6b\}\). The closest is the Li–Shi method; the gap is to extend its local catalogue of singles / couples to one \(A_3\) component while keeping the budget at most 6.

## Conclusions and limitations

- The hand-written proof route (extending the Li–Shi catalogue to an \(A_3\) component) was only proposed, not carried out; Example 5.3 was then settled by a computer certificate ([[example-5-3-finite-state-certificate]]).
- The historical results are stated under the assumptions of the original papers and were not verified line by line. Rereading four of them (Xi, Zhou, Shi–Yang, Li–Shi) on 2026-10-15 confirmed further that all of them prove statements of the form \(\deg f\le N(W)\), and the local forbidden-prefix lemmas were extracted, see [[tail-literature-coverage]].
- Corresponding concept: [[chen-hu-special-cases]].

## Reproduction

Nothing executable; the library metadata are in the research repository's `library/catalog.json`.

## Sources

- Research repository `reports/historical-optimal-bounds.md` (Q7)
- Research repository `research/literature/boundedness-method-map.md` §1–§5
- Research repository `library/*.md`, the entries of the five historical papers, and `library/catalog.json` (commit `8564d72`, 2026-09-01)
- Main project `progress.md` 2026-09-01, first three entries
