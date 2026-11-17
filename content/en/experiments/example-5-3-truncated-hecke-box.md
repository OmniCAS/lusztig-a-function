## Question

The Coxeter matrix of [[example-5-3]] is

\[
\begin{pmatrix}1&6&2&2\\6&1&3&3\\2&3&1&2\\2&3&2&1\end{pmatrix},
\]

\(N(W)=6\) (the largest cores are \(\{1,2\}\cong I_2(6)\) and \(\{2,3,4\}\cong A_3\)), while Chen–Hu construct an intersecting set of size 7, so \(N'(W)\ge7\). The original question: for equal parameters, is there a structure constant of degree 7?

## Method

Use [[exact-verifier]] to enumerate all products in a truncated box and track the highest degree.

## Scale and parameters

- \(\ell(x)\le6,\ \ell(y)\le8\), \(L=(1,1,1,1)\).
- 96,492 products, 243,822 nonzero structure constants; about 159 seconds.

## Result

- The observed largest degree is 6; both largest cores were found independently by the verifier.
- On 2026-09-01 the evidential status was corrected: by [[naive-degree-bound]], \(\deg f_{x,y,z}\le\min\{L(x),L(y)\}\), and in the box always \(\ell(x)\le6\), so terms of degree 7 are excluded a priori. The run can serve only as a regression test (it checks the matrix, the parabolic enumeration and the multiplication, and reaches the lower bound 6 again), not as evidence that “there is no term of degree 7”.
- From then on the verifier writes `can_test_degree_above_bound` into its results automatically; for this example it is `false`.

## Conclusions and limitations

- Superseded by [[example-5-3-finite-state-certificate]], which proves the optimal bound for every word length and every positive weight.
- The lesson was written into the project's verification standards: a truncated box that, by the general inequality, already cannot go beyond \(N_L(W)\) must be labelled a regression test. A real search for terms of degree 7 needs elements of length \(\ge7\) on both sides at least.

## Reproduction

```bash
cd research
sage -python sagecode/run_examples.py   # case "Chen-Hu Example 5.3, truncated"
```

## Sources

- Research repository `reports/computational-verification.md` §4, §7, §9
- Research repository `reports/verification-results.json` (`counterexample_search_scope.can_test_degree_above_bound = false`)
- Main project `progress.md` 2026-08-31 and 2026-09-01 (“correct the evidential status of the old truncated Example 5.3 result”)
- Main project `PRD.md`, “Stage 3 · verification standards”
