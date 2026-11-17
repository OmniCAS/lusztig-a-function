## Question

Can the finiteness of Brink–Howlett [[elementary-roots]] turn the sandwich problem for [[example-5-3]] into an all-length computation on a finite automaton? This was a theory-oriented prototype built outside the research repository.

## Method

- Generate the elementary roots exactly in \(\mathbb Q(\sqrt3)\): starting from the simple roots, add \(s(\alpha)\) only when \(-1<\langle\alpha,\alpha_s\rangle<0\); no floating-point sign tests.
- Build the [[cone-type-automaton]] recognizing reduced words, with elementary inversion sets as states, and minimize the DFA ([[finite-automaton]]).
- For both cores, check the language inclusion \(\operatorname{Red}(W^I)\operatorname{Red}(w_I)\operatorname{Red}({}^IW)\subseteq\operatorname{Red}(W)\) by reachability on the product graph of the reversed languages.
- Write a separate standard-library checker that imports neither Sage nor the generator, and rebuilds the root closure, the DFA, the blocks of the minimization and the reachability closure.

## Scale and parameters

- 23 elementary roots, 174 elementary-inversion states, 408 ascent transitions, minimized to 100 cone states.
- On the 100-state graph, 3,453 pair states / 8,276 edges are checked for each core; the reversed subset determinization needs only 126 / 127 product states.
- Sage cross-check: 3,350 elements of word length 0–12, 13,400 right-neighbour transitions.

## Result

- For both cores the product graph of the reversed languages has no non-reduced sink.
- A 1.3 MB certificate `sandwich-certificate.json` was generated, SHA-256 `c620ec24d904e6a627f14ca40158fecdd4c3eeb527051431ce7c7d45799a7a37` (a read-only recomputation at the time of writing agrees); the independent checker passes.
- The coset candidate counts within length 8 reproduce the 130 / 71 of the finite-box search.

## Conclusions and limitations

The prototype was moved into the research repository the same day and split into two formal certificates: the Hecke deletion bound [[example-5-3-finite-state-certificate]] and the language inclusion [[example-5-3-sandwich-automaton]] (this entry is superseded by the latter). The prototype files remain under the main project's `playground/` and were not put under version control.

## Reproduction

```bash
cd project/playground/sandwich-theory
python3 check_sandwich_certificate.py                       # standard-library checker
sage -python sandwich_automaton_prototype.py   # regenerate (needs Sage)
```

## Sources

- Main project `progress.md` 2026-09-01 (“completed a theory-oriented prototype outside the repository, in `playground/sandwich-theory/`”, and the two entries after it)
- Main project `playground/sandwich-theory/sandwich_automaton_prototype.py`, `check_sandwich_certificate.py`, header comments
- Research repository `research/sandwich/two-sided-exploration.md` §3, §8 (closure rules)
