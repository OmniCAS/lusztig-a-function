## Question

On concrete finite Coxeter groups, is the largest degree of the standard-basis structure constants \(f_{x,y,z}\) ([[structure-constants-f]]) exactly [[nlw-candidate|\(N_L(W)\)]]? The run also serves as a correctness check of the verifier itself.

## Method

The independent SageMath verifier of the research repository ([[exact-verifier]]):

- Write \(y\) as a reduced word and multiply on the right one letter at a time, updating by the rules of [[deletion-expansion]]; the fast layer keeps only the largest degree of each state and one path realizing it (the leading coefficients of all branches are positive, so taking the maximum where branches merge cancels nothing).
- At the end, recompute the full Laurent polynomial for the extremal \((x,y,z)\) and assert that its degree agrees with the dynamic programme.
- \(N_L(W)\) is computed by enumerating all finite parabolic subgroups; inputs with different weights on an odd edge are rejected.

## Scale and parameters

| Input | Group order | Products | Nonzero structure constants |
|---|---:|---:|---:|
| \(A_2,\ L=(1,1)\) | 6 | 36 | 69 |
| \(A_3,\ L=(1,1,1)\) | 24 | 576 | 2,045 |
| \(B_3,\ L=(1,1,2)\) | 48 | 2,304 | 13,574 |

SageMath 10.9; under 0.2 seconds per example. The test suite also compares, term by term, the fast degree with the exact expansion for all 36 products of \(A_2\).

## Result

The observed largest degrees are 3, 6, 12, each equal to \(N_L(W)\). The extremal witness for \(A_2\) is

\[
f_{w_0,w_0,w_0}=-v^{-3}+2v^{-1}-2v+v^3 .
\]

## Conclusions and limitations

- This is a proof by exhaustive computation on three concrete inputs. The optimal bound for finite type is itself a classical result ([[finite-type-known]]), so the main value of this entry is to validate the implementation and to supply numbers for [[running-example-dihedral]].
- The verifier does not construct the Kazhdan–Lusztig basis; it only checks the degree bound for the standard-basis structure constants.

## Reproduction

```bash
cd research
sage -python sagecode/run_examples.py        # writes reports/verification-results.json
sage -python -m unittest tests.test_lusztig_bound_verifier -v
```

## Sources

- Research repository `reports/computational-verification.md` §1–§5
- Research repository `reports/verification-results.json` (`generated_at` 2026-09-01T04:37Z, containing the three cases with `mode: exhaustive`)
- Research repository `sagecode/lusztig_bound_verifier.py`, `sagecode/run_examples.py`, `sagecode/README.md`
- Main project `progress.md` 2026-08-31
