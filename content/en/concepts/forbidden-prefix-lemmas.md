## Statement

Notation: \(u=x\cdot y\) means \(u=xy\) and \(\ell(u)=\ell(x)+\ell(y)\). “\(w\) has reduced suffix \(v\)” means \(w=w'\cdot v\); reduced prefixes are defined likewise. Applying this to \(w^{-1}\) switches between the prefix and the suffix forms.

**Xi 2012 Lemma 2.2.** Let \(r,s,t\in S\) be such that \(rs\), \(rt\), \(st\) all have order \(>2\) (\(\infty\) allowed). Then there is no \(w\in W\) with
\[
w=w_1r=w_2st,\qquad \ell(w)=\ell(w_1)+1=\ell(w_2)+2,
\]
i.e. no element has both \(r\) and \(st\) as reduced suffixes. Li–Shi 2019 §1.6(4) restate it in prefix form: if \(3\le m_{st},m_{su},m_{tu}\le\infty\), then \(st\cdot x\ne u\cdot y\) for all \(x,y\).

**Li–Shi 2019 Lemma 2.7.** Let \(s,t,u\in S\) be pairwise distinct with \(m_{st}\ge 4\), \(m_{su}\ge 4\). Then \(st\cdot x\ne u\cdot y\) for all \(x,y\in W\); i.e. no element has both \(st\) and \(u\) as reduced prefixes.

Results of the same kind:

- Li–Shi Lemma 2.8: if \(m_{st},m_{ut}\ge 4\), then \(st\cdot x\ne ut\cdot y\). Lemma 2.9: if \(s,t,u,v\) are pairwise distinct, \(m_{st},m_{tu}\ge 4\) and \(\max\{m_{sv},m_{tv},m_{uv}\}\ge 4\), then \(st\cdot x\ne uv\cdot y\).
- Zhou 2013, under \(m_{rt}=2\), \(m_{st}=3\), \(m_{sr}\ge 7\): Lemma 3.1, there is no \(w=(w_1)(st)=(w_2)(sr)\); Corollaries 3.2, 3.3 and Lemma 3.4 are derived from it. Under \(m_{rt}=2\), \(m_{sr},m_{st}\ge 4\) there are Lemmas 4.1–4.3.

All these lemmas hold in **every** Coxeter group, as long as it contains generators satisfying the label conditions.

## Intuition

**Proof of Xi Lemma 2.2 (induction on \(\ell(w)\)).** \(r,t\) are both right descents of \(w\), so \(W_{\{r,t\}}\) is finite and \(w=w_3\cdot w_{rt}\) (Xi Lemmas 1.2–1.3). Since \(m_{rt}\ge 3\), \(w_{rt}\) has \(trt\) as a reduced suffix, so \(w=w_4\cdot trt\). Comparing with \(w=w_2\cdot st\) gives \(w_2s=w_4tr\). This element has length \(\ell(w)-1\) and has both \(s\) and \(tr\) as reduced suffixes: it is the same configuration with the letters rotated, \((r,s,t)\to(s,t,r)\). The hypothesis is symmetric in the three pairs of labels, so induction gives a contradiction.

**Proof of Li–Shi Lemma 2.7.** Take a counterexample \(st\cdot x=u\cdot y\) with \(\ell(y)\) minimal. By §1.6(4)–(5) ((4) is Xi 2.2; (5): if two length-additive decompositions have disjoint supports, then the labels across the supports are finite), \(m_{tu}=2\) and \(m_{su}<\infty\). Repeated use of §1.6(3) (when the descent set is \(I\), \(w_I\) can be extracted as a whole block; four times, with \(m_{st}<\infty\) from §1.6(5) on the way), together with \(4\le m_{st}<\infty\), give a new \(st\cdot x_0=u\cdot x_3\) with \(\ell(x_3)<\ell(y)\), a contradiction.

**Why only the local labels matter.** The two proofs use only three kinds of facts: (i) two descent generators generate a finite parabolic subgroup, whose longest element can be extracted; (ii) the braid relations in a dihedral group; (iii) the labels among the three or four generators involved. The induction always stays in the same \(W\), and involves neither other generators nor the rank. The papers state the lemmas under global assumptions (Xi §2 assumes the graph is complete, Li–Shi assume no 3-edges from §2 on, Zhou §3 assumes rank 3), but the proofs of these lemmas do not use them. This is the conclusion of the main project's rereading of 2026-10-15; this page rechecked the proofs of Xi 2.2 and Li–Shi 2.7 line by line, and checked that the proof of Zhou 3.1 uses only \(W_{\{r,t\}}=\{e,r,t,rt\}\), \(w_{sr}\), \(w_{st}\) and \(m_{sr}\ge 7\).

## Examples

- **The label conditions cannot be dropped.** In \(A_3\) (\(s_1\text{—}s_2\text{—}s_3\), \(m_{s_1s_3}=2\)), \(w=s_1s_2s_3s_1=s_2s_1s_2s_3\) has length 4 and has both the reduced suffix \(s_1\) and the reduced suffix \(s_2s_3\). With \(r=s_1\), \(s=s_2\), \(t=s_3\), only \(m_{rt}=2\) violates the hypothesis of Xi 2.2, and the conclusion fails.
- **Examples where they apply.** The affine \(\widetilde A_2\) (all three edges labelled 3) satisfies Xi 2.2; in the affine \(\widetilde C_2\) (\(s_0\overset{4}{\text{—}}s_1\overset{4}{\text{—}}s_2\)), Li–Shi 2.7 applies with centre \(s=s_1\): no element has both \(s_1s_0\) and \(s_2\) as reduced prefixes.
- **Example 5.3 has no triple to which they apply.** Its triples have labels \(\{6,3,2\}\), \(\{3,3,2\}\), \(\{2,2,2\}\): each contains the label 2, so Xi 2.2 does not apply; no generator has two edges \(\ge 4\), so Li–Shi 2.7–2.9 do not apply; \(6<7\), so Zhou 3.1–3.4 do not apply either. This is one of the reasons why the earlier literature cannot settle this example directly.

## Role in the problem

- They are the local engine of the proofs of Xi, Zhou and Li–Shi: they block every cancellation in the sandwich except in the designated cases (e.g. Xi Lemma 2.5, Zhou Lemma 3.5, Li–Shi Theorem 3.5).
- Being local, they can be carried over directly to systems of any rank. In the rank-4 large-label tail the main project uses Xi 2.2 and Li–Shi 2.7 to block first-step (\(p=1\)) cancellations, which covers part of the mixed rows (main project `progress.md` 2026-10-15; [[literature-coverage]]). This is a product at the level of coverage and planning; it has not yet closed the tail lemmas.

## Sources

- Xi 2012 (arXiv:1106.2424v1) Lemmas 1.2–1.3, Lemma 2.2 (and the Remark after Lemma 2.3).
- Li–Shi 2019 §1.5–1.6 (in particular §1.6(3)–(6)), Lemmas 2.7–2.10.
- Zhou 2013 (J. Algebra 384) §1.1(c)(d), Lemma 3.1, Corollaries 3.2–3.3, Lemma 3.4, Lemmas 4.1–4.3.
- Main project `progress.md`, entry of 2026-10-15.
