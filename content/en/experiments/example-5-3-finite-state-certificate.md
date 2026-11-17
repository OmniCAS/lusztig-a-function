## Question

In [[example-5-3]] the odd edges force \(L(s_2)=L(s_3)=L(s_4)=b\), and the even edge allows \(L(s_1)=a\), with \(a,b>0\); then \(N_L(W)=\max\{3a+3b,6b\}\). Is \(\deg f_{x,y,z}\le N_L(W)\) for all \(x,y,z\in W\) and all positive weights?

## Method

Write the Hecke branches of [[deletion-expansion]] as a finite product automaton:

- States \((P,Q)\): \(P\) is a state of the Brink–Howlett automaton, which recognizes the prefix of \(y\) read so far and guarantees that the input is reduced; \(Q\) abstracts the current branch.
- Reading \(s\): if it is an ascent of \(Q\), \(Q\) advances deterministically; if it is a descent, one may “stay” (record one stay, of weight \(L(s)\)) or move to any predecessor satisfying \(\mu(Q',s)=Q\). Allowing all backward predecessors is a sound over-approximation: spurious paths may be added, but no real path is missed.
- Two integer max-plus potential functions \(h\), with \(h(u)\ge\mathrm{weight}(u\to v)+h(v)\) verified edge by edge: one counts all stays, the other only \(s_1\)-stays.
- An independent checker, which does not import the generator, reimplements the arithmetic of \(\mathbb Q(\sqrt3)\) and rebuilds all roots, states, transitions, the product graph and the inequalities.

## Scale and parameters

- 23 elementary roots, 174 states, 408 transitions ([[elementary-roots]], [[cone-type-automaton]]).
- A product automaton with \(174^2=30{,}276\) states and 112,744 deduplicated edges.
- An augmented reachability audit with 64,259 states \((P,Q,d)\); by number of stays \(d=0,\dots,6\) they are 30,276 / 19,361 / 8,830 / 3,512 / 1,500 / 645 / 135.
- Pure Python standard library; the certificate JSON has about 64k lines. The checker runs in about 0.2 seconds on the local machine.

## Result

Every deletion path satisfies

\[
A+B\le6,\qquad A\le3,
\]

where \(A\) is the number of \(s_1\)-stays and \(B\) the number of the other stays; a seventh stay is unreachable. Hence for \(a\ge b\), \(Aa+Bb\le3(a-b)+6b=3a+3b\), and for \(a\le b\), \(Aa+Bb\le6b\); that is,

\[
\deg_v f_{x,y,z}\le\max\{3a+3b,6b\}=N_L(W)
\]

holds for all \(x,y,z\). The squares of the longest elements of the two largest cores attain \(3a+3b\) and \(6b\) respectively, so the bound is sharp. This is [[example-5-3-certificate]]: Example 5.3 satisfies [[lusztig-conjecture-13-4]] and is not a counterexample.

## Conclusions and limitations

- A computer-assisted proof. The mathematical trust boundary is the Brink–Howlett elementary-root theorem and the correctness of the Hecke path simulation described above; the finite data and the graph inequalities are recomputed by the independent checker.
- It settles only this one Coxeter system and does not imply the general conjecture.
- The 100-state minimal cone DFA cannot replace the 174-state automaton: language equivalence does not preserve the deletion history and produces spurious seventh stays (see [[hecke-deletion-shortcuts-refuted]]).
- The certificate was rechecked on 2026-09-04 (research environment) and 2026-09-05 (another research environment); on 2026-10-15 the checker and the hash check were run again, read-only, with the same results.

## Reproduction

```bash
cd research
(cd certificates && sha256sum -c SHA256SUMS)
python3 sagecode/check_finite_state_certificate.py       # independent checker
python3 sagecode/finite_state_bound_certificate.py       # regenerate the certificate
```

## Sources

- Research repository `reports/example-5.3-finite-state-proof.md` (Q9)
- Research repository `research/sandwich/two-sided-exploration.md` §4–§5
- Research repository `certificates/README.md`, `certificates/example-5.3-finite-state.json` (field `augmented_audit`), `certificates/SHA256SUMS`
- Research repository `sagecode/finite_state_bound_certificate.py`, `sagecode/check_finite_state_certificate.py` (commit `f71e720`, 2026-09-01)
- Main project `progress.md` 2026-09-01, 2026-09-04
