## Question

Take equal parameters and \(N(W)=\max\{\ell(w_I): W_I\text{ finite}\}\). If \(N(W)\) is a bound, is it true that for \(\ell(w_I)=N(W)\), \(x\in W^I\), \(y\in{}^IW\) always

\[
\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\,?
\]

## Method

Write \(w=w_I\), \(N=\ell(w)\), \(\xi=v-v^{-1}\).

1. [[longest-element-square]]: in \(T_w^2\), the coefficient of \(T_w\) contains the unique highest term \(\xi^N\) (take the “stay” branch at every step along a reduced word).
2. Since \(x\in W^I\), \(y\in{}^IW\) ([[coset-representatives]]), \(T_{xw}=T_xT_w\) and \(T_{wy}=T_wT_y\), so \(T_{xw}T_{wy}=T_xT_w^2T_y\).
3. If the whole is not additive, then some step goes down when \(T_xT_wT_y\) is expanded; choosing the stay branch there gives a coefficient with a factor \(\xi\); multiplied with \(\xi^NT_w\), this produces a coefficient of degree \(\ge N+1\).
4. The expansion in the standard basis lies in \(\mathbb N[\xi]\), so nothing cancels; this contradicts \(N(W)\) being a bound.

## Scale and parameters

A pen-and-paper proof, stated for equal parameters; a weighted version has to record the weight of the descending step together with \(L(w_I)\).

## Result

[[sandwich-necessary]] holds: Lusztig's optimal bound ([[lusztig-conjecture-13-4]]) implies that every maximal spherical longest-element sandwich attaining \(N(W)\) is length-additive. The same argument also shows where [[nlw-lower-bound]] comes from.

## Conclusions and limitations

- Necessary, not sufficient: additivity of the sandwich rules out only one mechanism for producing high-degree terms; multiplication paths may still accumulate contributions across several smaller spherical blocks.
- “Attains \(N(W)\)” cannot be dropped; for a counterexample see [[affine-c2-negative-control]].
- All later sandwich scans (the rank-4 frontier, the tail certificate) test this necessary condition, not Conjecture 13.4 itself.

## Reproduction

No code; the full proof is in the research repository, `reports/maximal-spherical-sandwich.md`, section “Proof of necessity”.

## Sources

- Research repository `reports/maximal-spherical-sandwich.md` (Q8, commit `8564d72`, 2026-09-01)
- Research repository `research/literature/boundedness-method-map.md` §4
- Main project `progress.md` 2026-09-01 (the entry “Add Q8”)
