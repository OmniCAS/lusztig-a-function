## Question

Outside the \(A_3\) core of [[example-5-3]] there are only two layers of bridge roots. If the \(A_3\) core \(\{2,3,4\}\) is fixed and the way the single outside vertex is attached is varied, can a sandwich counterexample be found?

## Method

Parametrize rank-4 matrices by the three edges between the outside vertex 1 and the core,

\[
(m_{12},m_{13},m_{14})\in\{2,3,4,5,6,\infty\}^3,
\]

and remove duplicates by swapping the generators 3 and 4. Keep only the cases in which the \(A_3\) core attains the global \(N(W)=6\); for each case, decide the language inclusion at all lengths (the method of [[sandwich-language-certificate]]), and record the number of core-saturation images and the number of cone types.

## Scale and parameters

- 126 deduplicated matrices; 40 skipped because the core is not maximal, 86 eligible.
- Largest automaton 174 states, largest number of product states 127; 0 overflows of the state limit.

## Result

- All 86 pass, 0 counterexamples.
- Only \((6,2,2)\), i.e. Example 5.3, has more than one elementary core-saturation image (3 of them); in the other 85 cases everything collapses to a single state. The three images of Example 5.3 are still the same cone type after minimization (consistent with [[sandwich-cone-type]]).

## Conclusions and limitations

- For these 86 infinite Coxeter systems, the sandwich proposition for the designated core holds at all word lengths.
- A constructive conclusion: “bridge roots occur” is not by itself enough to produce a counterexample; the difference must still give distinct cone types after DFA minimization, so the next candidates need deeper or branching interfaces. This led to [[rank5-directed-scans]] and to the full rank-4 scan [[rank4-gate-scan-through-label-7]].

## Reproduction

```bash
cd research
sage -python sagecode/sandwich_family_scan.py --labels 2,3,4,5,6,inf --keep-going
```

## Sources

- Research repository `reports/sandwich-family-scan.json` (`generated_at` 2026-09-01T09:56Z, field `summary`)
- Research repository `research/sandwich/two-sided-exploration.md` §6.3
- Research repository `sagecode/sandwich_family_scan.py`, `tests/test_sandwich_family_scan.py`
- Main project `progress.md` 2026-09-01 (“add theory-oriented scans of matrix families”)
