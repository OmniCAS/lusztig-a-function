## Question

Do the two largest cores \(\{1,2\}\cong I_2(6)\) and \(\{2,3,4\}\cong A_3\) of [[example-5-3]] satisfy the length additivity of [[sandwich-necessary]] at all word lengths?

## Method

For fixed \(I\), the three languages \(\operatorname{Red}(W^I)\), \(\operatorname{Red}(w_I)\), \(\operatorname{Red}({}^IW)\) are all regular; since \(y\in{}^IW\iff y^{-1}\in W^I\), the third can be recognized by the reversed NFA of the Brink–Howlett automaton. The proposition is equivalent to

\[
\operatorname{Red}(W^I)\,\operatorname{Red}(w_I)\,\operatorname{Red}({}^IW)\subseteq\operatorname{Red}(W),
\]

and one checks on the product automaton whether the non-reduced sink is reachable ([[finite-automaton]], [[cone-type-automaton]]). In addition, gate uniqueness ([[sandwich-cone-type]]) is checked directly on the 100-state minimal cone DFA.

## Scale and parameters

- The 174-state elementary-inversion automaton, 100 minimal cone states.
- \(I_2(6)\): 126 product states; \(A_3\): 127 product states.
- Pure Python (reusing the construction of the research repository's `finite_state_bound_certificate.py`), no Sage needed.

## Result

- For both cores the non-reduced sink is unreachable; the verdict of the certificate is `proved_for_all_lengths`.
- \(I_2(6)\): \(W^I\) corresponds to 39 automaton states, and after multiplication by \(w_I\) all of them collapse to the same state (which contains exactly the six positive roots of \(I_2(6)\)).
- \(A_3\): \(W^I\) corresponds to 23 states, and after multiplication by \(w_I\) 3 remain; they differ only by an outside bridge-root chain of length at most 2, and in the minimal DFA the three are the same cone type.
- The shortest cone representatives with right descent sets \(\{1,2\}\) and \(\{2,3,4\}\) are both unique, and are exactly the corresponding \(w_I\).

This is the instance of [[sandwich-language-certificate]] for Example 5.3.

## Conclusions and limitations

- The sandwich proposition for Example 5.3 holds at all word lengths; this supersedes the finite-box search [[example-5-3-sandwich-box-search]] and the prototype [[example-5-3-automaton-prototype]].
- This conclusion is weaker than [[example-5-3-finite-state-certificate]] (which proves the optimal bound directly), but it gives a direct finite certificate of gate uniqueness, and it suggested the later direction of constructing counterexamples via “interface depth and branching”.

## Reproduction

```bash
cd research
python3 sagecode/sandwich_automaton_certificate.py     # regenerates; should give no diff against the committed certificate
```

## Sources

- Research repository `certificates/example-5.3-sandwich-automaton.json` (`verdict`, `cases`) and `certificates/README.md`
- Research repository `research/sandwich/two-sided-exploration.md` §3 “State compression for Example 5.3”
- Research repository `reports/example-5.3-finite-state-proof.md`, `reports/maximal-spherical-sandwich.md`
- Main project `progress.md` 2026-09-01, 2026-09-04 (regenerated, no diff)
