## Statement

**Theorem 1.4** (Chen–Hu v10). Let \(x,y\in W\), and let \(y=s_1s_2\cdots s_k\) be a reduced expression. Let \(1\le i_1<i_2<\cdots<i_p\le k\) be such that (1.3) holds for all \(n=1,2,\dots,p\) (i.e. \(I=(i_1,\dots,i_p)\) is an [[deletion-sequence|admissible deletion sequence]]). Then there exists an [[intersecting-set|intersecting set]] \(\mathfrak{Q}\subseteq\mathfrak{P}\) with \(|\mathfrak{Q}|=p\).

The paper points out explicitly that the statement of Theorem 1.4, as well as the definition of intersecting sets, is independent of the weight function \(L\).

For the proof see §3: Theorem 3.1 constructs \(\mathfrak{Q}_1,\dots,\mathfrak{Q}_p\) step by step using the five invariants \(\mathbf{C},\mathbf{I},\mathbf{H},\mathbf{S},\mathbf{U}\), and one takes \(\mathfrak{Q}=\mathfrak{Q}_p\) ([[induction-invariants]]).

## Intuition

In one sentence: **every length-decreasing deletion corresponds to a wall, and these walls can be chosen to intersect pairwise inside the Tits cone.**

The \(n\)-th deletion corresponds to the wall \(H_n\) crossed by the gallery. [[chamber-path]] translates the descent condition (1.3) into “\(H_n\) separates \(x_1C\) and \(e_{n-1}C\)”. But \(H_1,\dots,H_p\) themselves need not intersect pairwise, so at each step, when it adds \(H_n\), the paper reflects in \(H_n\) the old walls that would break one-sidedness ([[repair-construction]]). The key to closing the whole construction is [[prop-3-11]].

From \(\mathbf{S}(p)\) and §2.3 one can also read off directly where \(\mathfrak{Q}\) lies: every wall of \(\mathfrak{Q}\) separates \(x_1C\) and \(x_ps_{i_p}C\), so all of them are walls crossed by the gallery between step \(i_1\) and step \(i_p\), i.e. \(p\) of these \(i_p-i_1+1\) walls. The repair merely reselects among these walls.

## Examples

- **\(A_2\), \(x=y=w_0\), \(I=\{1,2,3\}\).** No wall is reflected in the construction, and \(\mathfrak{Q}=\{H_{\alpha_t},H_{\alpha_s+\alpha_t},H_{\alpha_s}\}\), of size \(3=p\) ([[induction-invariants]]).
- **Affine \(\widetilde A_2\), \(x=rsrtr\), \(y=trtst\), \(I=(1,3,5)\).** \(H_1\) and \(H_3\) are parallel, and \(\{H_1,H_2,H_3\}\) is not an intersecting set; the construction gives \(\mathfrak{Q}=\{H_{\delta+\alpha_r+\alpha_s},H_{\delta+\alpha_r},H_{\delta-\alpha_s}\}\). Here \(H_{\delta+\alpha_r+\alpha_s}\) is the wall crossed by the gallery at the undeleted step 2 (Example 1 on [[repair-construction]], computed directly on that page).

## Role in the problem

This is the bridge from algebra to geometry.

- Together with [[chen-hu-thm-1-5]] it gives \(p\le N'(W)\); the degree estimate in [[deletion-sequence]] then gives \(\deg f_{x,y,z}\le N'(W)L_m\), which is [[chen-hu-main-theorem]].
- Appendix B restates it with 2-spherical sets of roots and locates the intersecting set inside \(N(y)\cap N(z)\) ([[appendix-b-theorem]]).

## Common pitfalls

- **Only one direction.** The theorem says “deletion sequence \(\Rightarrow\) intersecting set”; it does not say that every intersecting set comes from a deletion sequence. [[example-5-3]] has an intersecting set of size 7; and LeanProver's finite-state certificate ([[example-5-3-certificate]]) proves that in this example every expansion path deletes at most 6 times. So the intersecting set of size 7 is not any \(\mathfrak{Q}_p\).
- **\(\mathfrak{Q}\) is in general not \(\{H_1,\dots,H_p\}\).** Even when the latter happens to be an intersecting set, the construction may reflect walls ([[repair-construction]], Example 2).
- **Independent of the weights.** The weight function enters the degree estimate only through \(\deg\xi_I=\sum_nL(s_{i_n})\); multiplying \(p\) uniformly by \(L_m\) is one of the reasons why \(N'_L(W)\) is not optimal.
- **\(\mathfrak{Q}\) is not an invariant of \((x,y,z)\).** It depends on the choice of the reduced expression and of the deletion sequence.

## Sources

- Chen–Hu v10 Theorem 1.4, §1.2 (the reduction), Theorem 3.1 and §3 (the proof).
- Chen–Hu v10 Appendix B, Theorem B.1 (the reformulation supplied by a referee).
- Project reports proof-strategy.md §2–6, example-5.3-finite-state-proof.md.
