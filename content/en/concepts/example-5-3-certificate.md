## Content

The Coxeter matrix of [[example-5-3]] is
\[
\begin{pmatrix}1&6&2&2\\6&1&3&3\\2&3&1&2\\2&3&2&1\end{pmatrix}.
\]
Since \(m_{23}=m_{24}=3\) are odd, every weight function satisfies \(L(s_2)=L(s_3)=L(s_4)\); \(m_{12}=6\) is even, so \(L(s_1)\) can be different. So the positive weight functions are exactly
\[
L(s_1)=a,\qquad L(s_2)=L(s_3)=L(s_4)=b\qquad(a,b>0).
\]
The candidate bound comes from the two largest finite parabolic subgroups: the longest element of \(\{s_1,s_2\}\cong I_2(6)\) has 3 letters \(s_1\) and 3 letters \(s_2\), of weighted length \(3a+3b\); the longest element of \(\{s_2,s_3,s_4\}\cong A_3\) has 6 letters, of weighted length \(6b\). All other spherical subsets are shorter (for example \(\{s_2,s_3\}\cong A_2\), \(\{s_1,s_3,s_4\}\cong A_1^3\)), while \(\{s_1,s_2,s_3\}\), with labels \((6,3,2)\), is the affine \(\widetilde G_2\) and is infinite. So \(N_L(W)=\max\{3a+3b,\,6b\}\).

**Result (LeanProver certificate).** For all \(x,y,z\in W\) and all positive weights \((a,b)\),
\[
\deg_v f_{x,y,z}\le\max\{3a+3b,\,6b\}=N_L(W).
\]
Hence Lusztig's Conjecture 13.4 holds for Example 5.3. For equal parameters \(a=b=1\) the bound is 6, and it is attained by [[nlw-lower-bound]].

### What A and B are

By the [[deletion-expansion]], fix a reduced word of \(y\) and multiply on the right one letter at a time; whenever the length decreases, one may choose to “stay” (delete the letter, picking up the factor \(v^{L(s)}-v^{-L(s)}\)) or to “move”. The weight of a deletion path is the sum of the weights of all letters at which it stays. Let

- \(A\) = the number of stays of the path at the letter \(s_1\);
- \(B\) = the number of stays at \(s_2,s_3,s_4\).

The weight of the path is \(Aa+Bb\). The certificate proves: **for every deletion path, \(A+B\le6\) and \(A\le3\).**

### How the degree bound follows

The leading coefficient of every path is \(+1\), so nothing cancels, and \(\deg_v f_{x,y,z}\) equals the largest weight of a path reaching \(z\).

- If \(a\ge b\): \(Aa+Bb=A(a-b)+(A+B)b\le3(a-b)+6b=3a+3b\).
- If \(a\le b\): \(Aa+Bb\le(A+B)b\le6b\).

Together the two cases give \(\le\max\{3a+3b,6b\}\).

### How the certificate controls infinitely many paths

1. Compute the Brink–Howlett elementary roots exactly in \(\mathbb Q(\sqrt3)\); there are 23 of them. The state of an element \(w\) is the set of elementary roots in \(N(w)\); there are 174 reachable states and 408 length-increasing transitions for reduced words. Whether \(s\) is a right descent of \(w\) can be read off directly from the state (check whether \(\alpha_s\) belongs to it).
2. Build the Hecke deletion product graph: a state is a pair \((p,q)\), where \(p\) is the state of the prefix of \(y\) read so far (guaranteeing that the word of \(y\) is reduced) and \(q\) is the state of the current element. When a letter \(s\) is read: if \(s\) increases the length at \(q\), both components advance; if it decreases the length, either stay (\(q\) unchanged, recording weight 1) or move to each predecessor state from which \(s\) leads to \(q\). This last step is a sound over-approximation: every real path has a counterpart in the graph. The product graph has \(174^2=30{,}276\) states and 112,744 edges.
3. Give two max-plus potential functions \(\varphi\): for every edge \(u\to u'\) of weight \(c\), \(\varphi(u)\ge c+\varphi(u')\), so the total weight of any path starting at \(u\) is at most \(\varphi(u)\). The first one counts “1 for every stay”, and its maximum on the initial states is 6; the second counts 1 only for stays at \(s_1\), and its maximum is 3. These are \(A+B\le6\) and \(A\le3\).

## Intuition

The group is infinite, but the information that decides “does the next letter decrease the length” takes only finitely many local states. So “the largest degree over infinitely many products” becomes a longest-path problem on a finite weighted graph; the potential function is a certificate that “the graph has no cycle along which stays can accumulate indefinitely, and from any starting point there are at most 6 stays”, and it can be checked edge by edge.

## Evidence and scope

- It covers all \(x,y,z\), all word lengths and all positive weight functions for this one Coxeter group. This is a computer-assisted proof, not a truncated experiment.
- The generator `finite_state_bound_certificate.py` and the checker `check_finite_state_certificate.py` are implemented separately: the checker does not import the generator, redoes the exact arithmetic in \(\mathbb Q(\sqrt3)\) independently, rebuilds the root closure, the automaton and the product graph, and verifies the potential inequalities edge by edge. Both use only the Python standard library. A rerun of the checker on 2026-09-04 passed, confirming that a seventh deletion is unreachable.
- Trust boundary: correctness depends on this Python checker; it has not yet been formalized in a proof assistant.
- It settles only Example 5.3; it proves neither the general Conjecture 13.4 nor the general sandwich proposition.

## Role in the problem

- It answers the question left by Chen–Hu: although Example 5.3 has an intersecting set of size 7 (\(N'(W)\ge7>N(W)=6\), see [[intersecting-invariant]]), it is not a counterexample to the conjecture, and the optimal bound holds there.
- It gives the first concrete instance of “the number of realizable deletions is strictly smaller than \(N'(W)\)”: here every deletion path stays at most 6 times, so Chen–Hu's seven walls cannot be realized by any Hecke deletion sequence, and \(N'(W)L_m\) is strictly larger than the true budget. For the follow-up questions see [[open-directions]].
- It established the method of “finite-state certificates”, later used for the all-length decision of the sandwich ([[sandwich-language-certificate]]) and for the rank-4 scan.

## Common pitfalls

- The old truncated box (\(\ell(x)\le6\)) does not constitute evidence here, see [[exact-verifier]]; the all-length conclusion comes only from this certificate.
- The 174-state automaton cannot be replaced by the 100-state minimal cone DFA: language equivalence of DFAs does not preserve the deletion history.
- \(A+B\le6\) bounds the number of stays, not the \(v\)-degree directly; the weights \(a,b\) are substituted only in the last step.

## Sources

- Research repository report `reports/example-5.3-finite-state-proof.md` (Q9)
- Research repository report `reports/computational-verification.md` §11
- Research repository `certificates/example-5.3-finite-state.json`, `certificates/README.md`, `certificates/SHA256SUMS`
- Research repository `sagecode/finite_state_bound_certificate.py`, `sagecode/check_finite_state_certificate.py`
- Main project `progress.md` 2026-09-04 (re-check of the certificate)
- Chen–Hu v10 Example 5.3
