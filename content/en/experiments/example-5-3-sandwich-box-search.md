## Question

[[example-5-3]] has two largest cores attaining \(N(W)=6\). Inside a finite length box, is the condition of [[sandwich-necessary]] violated? Unlike the structure-constant box, this is a direct and nontrivial counterexample search for the necessary condition.

## Method

Research repository `sagecode/sandwich_additivity_search.py`:

1. enumerate the elements with \(\ell\le8\);
2. for each core, keep the \(x,y\) with \(\ell(xw_I)=\ell(x)+6\) and \(\ell(w_Iy)=6+\ell(y)\) (i.e. additive on each side, in the sense of [[coset-representatives]]);
3. check exactly whether \(\ell(xw_Iy)<\ell(x)+6+\ell(y)\); on failure, output the reduced words, the three lengths and the defect.

## Scale and parameters

- 516 elements enumerated on each side (length \(\le8\)).
- \(I=\{1,2\}\): 130 additive candidates, \(130^2=16{,}900\) pairs, 255 seconds.
- \(I=\{2,3,4\}\): 71 additive candidates, \(71^2=5{,}041\) pairs, 93 seconds.
- In total 21,941 pairs, about 348 seconds.

## Result

No counterexample for either core. The report gives an extrapolation of the running time (about 39 minutes for length 10, about 4.1 hours for length 12; not a rigorous benchmark).

## Conclusions and limitations

- Passing rules out counterexamples only inside the box. The extrapolation shows that enlarging the square box is not the main route; finite-state compression should be used instead.
- Superseded by [[example-5-3-sandwich-automaton]], which proves sandwich additivity for both cores at all word lengths; from then on this search was kept only as a regression test. The candidate counts 130/71 were reproduced in [[example-5-3-automaton-prototype]].

## Reproduction

```bash
cd research
sage -python sagecode/sandwich_additivity_search.py --x-max-length 8 --y-max-length 8
```

## Sources

- Research repository `reports/sandwich-search-results.json` (`generated_at` 2026-09-01T04:28Z, with `pairs_checked` and `elapsed_seconds` for each core)
- Research repository `reports/computational-verification.md` §10 (including the table of extrapolated running times)
- Research repository `reports/maximal-spherical-sandwich.md`, “Current reliable status”
- Main project `progress.md` 2026-09-01
