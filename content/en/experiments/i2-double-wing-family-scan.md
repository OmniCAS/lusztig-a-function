## Question

If the dihedral core of [[example-5-3]] is replaced by a larger [[dihedral-coxeter-i2m|\(I_2(m)\)]], keeping the two \(A_2\) wings that share the centre, does a sandwich counterexample appear?

## Method

For

\[
M_m=\begin{pmatrix}1&m&2&2\\m&1&3&3\\2&3&1&2\\2&3&2&1\end{pmatrix},\qquad 6\le m\le12,
\]

decide the language inclusion at all lengths on \(\{1,2\}\) (of length \(m=N(W)\)), by the method of [[sandwich-language-certificate]].

## Scale and parameters

7 cases (\(m=6,\dots,12\)); in each, \(\{1,2\}\) attains \(N(W)=m\).

## Result

All 7 pass, 0 counterexamples; in each case the core collapses to a single saturation state, with at most 1 cone type.

## Conclusions and limitations

- Together with [[a3-one-node-family-scan]], this completely decides the sandwich language inclusion for 93 pairs (system, designated core), involving 92 distinct infinite Coxeter systems (the matrix for \(m=6\) is Example 5.3, which appears again as \((6,2,2)\) in the \(A_3\) family, with a different designated core).
- Only one parameter direction is covered; systematic checks with \(m\ge8\) were done later by the rank-4 frontier scan (from [[rank4-frontier-labels-8-15]] on).

## Reproduction

```bash
cd research
sage -python sagecode/sandwich_i2_family_scan.py
```

## Sources

- Research repository `reports/sandwich-i2-double-wing-scan.json` (field `summary`)
- Research repository `research/sandwich/two-sided-exploration.md` §6.3
- Main project `progress.md` 2026-09-01
