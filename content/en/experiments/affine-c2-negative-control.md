## Question

[[sandwich-necessary]] is stated only for spherical subsets attaining \(N(W)\). If the condition is relaxed to “\(I\) is a spherical subset maximal under inclusion” ([[spherical-subset]]), does the proposition still hold?

## Method

An exact length computation in the affine \(\widetilde C_2\) ([[coxeter-types]]):

\[
M=\begin{pmatrix}1&4&2\\4&1&4\\2&4&1\end{pmatrix},\qquad I=\{1,3\},\quad W_I\cong A_1\times A_1 .
\]

\(I\) is maximal under inclusion, but \(\ell(w_I)=2<N(W)=4\).

## Scale and parameters

A single explicit example, added to the research repository's regression tests as a negative control.

## Result

Take

\[
x=s_2s_1s_2,\qquad w_I=s_3s_1,\qquad y=s_2s_3s_2,
\]

then \(\ell(xw_I)=5=3+2\) and \(\ell(w_Iy)=5=2+3\), but \(\ell(xw_Iy)=6<3+2+3=8\). The relaxed version is false.

## Conclusions and limitations

- “Attains \(N(W)\)” is a necessary restriction. The proof of necessity produces only a term of degree \(\ell(w_I)+1\); when \(\ell(w_I)<N(W)\), this may still not exceed the conjectured bound, so the example does not contradict Lusztig's conjecture.
- On 2026-09-01 this example was “restored” as an explicit negative control: earlier reports had mentioned that \(\widetilde C_2\) has a counterexample with a smaller maximal core; on that day the concrete words were written out and added to the tests.

## Reproduction

```bash
cd research
sage -python -m unittest tests.test_sandwich_family_scan -v
```

## Sources

- Research repository `reports/maximal-spherical-sandwich.md`, “Two qualifications that cannot be dropped”
- Research repository `research/sandwich/two-sided-exploration.md` §1
- Research repository `tests/test_sandwich_family_scan.py` (the theoretical negative-control test)
- Main project `progress.md` 2026-09-01 (“restore the explicit negative control of the affine \(\widetilde C_2\)”)
