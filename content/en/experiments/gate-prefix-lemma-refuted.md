## Question

A natural strengthening suggested by an attempt at a direct proof:

> If a shortest cone representative \(g\ne w_I\) has \(D_R(g)=I\), where \(I\) is a spherical subset maximal under inclusion, then \(g\) has a [[weak-order]] prefix \(z\) with spherical support such that \(\ell(z)>\ell(w_I)\).

If this held, \(z\in W_J\) (\(J\) spherical) would give \(\ell(w_J)>\ell(w_I)\), so an \(I\) attaining \(N(W)\) could not have a bad gate, and the general sandwich proposition would follow (via [[sandwich-cone-type]]).

## Method

Research repository `sagecode/gate_obstruction_scan.py`: enumerate the isomorphism classes of connected rank-4 matrices with labels in \(\{2,3,4,\infty\}\), find in the minimal cone automaton all non-spherical gates whose descent set is an inclusion-maximal spherical subset ([[cone-types]]), and check whether each of them has a longer prefix with spherical support.

## Scale and parameters

250 matrix classes (246 nontrivial infinite + 4 finite), 94 relevant gates.

## Result

- 92 gates have a longer spherical prefix, **2 do not**; the strengthened lemma is false.
- Both failures occur in the matrix of affine type \(\widetilde C_3\) \(\begin{pmatrix}1&2&2&4\\2&1&4&2\\2&4&1&3\\4&2&3&1\end{pmatrix}\):

\[
g_1=s_1s_2s_3s_2s_3s_4s_1s_4,\ D_R(g_1)=\{1,2,4\};\qquad g_2=s_1s_2s_4s_1s_4s_3s_2s_3,\ D_R(g_2)=\{1,2,3\}.
\]

- In both, the descent core is \(I_2(4)\times A_1\), with \(\ell(w_I)=5\), and the longest spherical prefix also has length only 5; but the system also has a \(B_3\) core, and \(N(W)=9\). None of the 94 gates has a descent core attaining \(N(W)\), so there is no counterexample to the original proposition.

## Conclusions and limitations

- To derive “a longer spherical core exists” from “a bad gate”, one cannot require the longer core to appear as a single prefix of that gate; a general proof must track refinement dependencies across several spherical branches, or use information from both sides of the boundary roots at once.
- Exit code 2 of the script records “the expected failure of the lemma”, not an error of the scan itself. The failure has been fixed as the regression test `test_affine_c3_refutes_spherical_prefix_shortcut_only` (research repository `tests/test_sandwich_family_scan.py`).

## Reproduction

```bash
cd research
sage -python sagecode/gate_obstruction_scan.py --labels 2,3,4,inf --keep-going   # exit code 2 is expected
```

## Sources

- Research repository `reports/gate-obstruction-scan.json` (`tested_implication`, `summary`)
- Research repository `research/sandwich/two-sided-exploration.md` §3.1
- Research repository `sagecode/README.md`, “Proof-obstruction diagnostic”
- Research repository `reports/example-5.3-finite-state-proof.md`, last section
- Main project `progress.md` 2026-09-01 (“proposed from the direct-proof route, and refuted by machine, … an overly strong lemma”)
