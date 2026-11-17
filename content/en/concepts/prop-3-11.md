## Statement

Keep the notation of [[repair-construction]] (\(n\ge2\), \(\mathfrak{Q}_{n-1}=\mathfrak{A}\sqcup\mathfrak{B}\), \(\mathfrak{A}=\bigsqcup_i\mathfrak{A}_i\)), and let

\[
\mathfrak{B}_\sigma:=\{P\in\mathfrak{Q}_{n-1}:\ \sigma_nP\ \text{separates}\ x_1C\ \text{and}\ e_nC\}.
\]

**Proposition 3.11** (Chen–Hu v10). \(\mathfrak{B}_\sigma\subseteq\mathfrak{B}\). Equivalently \(\mathfrak{A}\cap\mathfrak{B}_\sigma=\varnothing\), i.e. (equation (3.3))

\[
\mathfrak{A}_i\cap\mathfrak{B}_\sigma=\varnothing\qquad\text{for all } i\ge0 .
\]

### Structure of the proof

**\(i=0\).** This is Lemma 3.6: if \(P\in\mathfrak{A}_0\), Lemma 3.5(2) says that \(\sigma_nP\) does not separate \(x_1C\) and \(e_nC\), so \(P\notin\mathfrak{B}_\sigma\).

**\(i\ge1\), by contradiction.** Suppose \(P_i\in\mathfrak{A}_i\cap\mathfrak{B}_\sigma\). Following the definition of the \(\mathfrak{A}_j\) backwards, choose a chain \(P_0\in\mathfrak{A}_0,\ P_1\in\mathfrak{A}_1,\ \dots,\ P_i\) such that (equation (3.4))

\[
\sigma_nP_j\mathbin{\overset{\circ}{\cap}}P_{j+1}=\varnothing\qquad(j=0,\dots,i-1).
\]

These \(P_j\) all lie in \(\mathfrak{Q}_{n-1}\), so they intersect pairwise, and they all intersect \(H_n\) (Lemma 3.4). Write \(P^{x_1,-}\) for the open half-space of \(V^*\setminus P\) not containing \(x_1C\). The proof consists of three lemmas and a final step:

- **Lemma 3.12** (\(i\ge2\), \(2\le j\le i\)): \(P_{j-2}\mathbin{\overset{\circ}{\cap}}H_n\) and \(P_j\mathbin{\overset{\circ}{\cap}}H_n\) lie on the same side of \(\sigma_nP_{j-1}\). Reason: by (3.4), \(\sigma_nP_{j-1}\) avoids both \(P_j\) and \(P_{j-2}\) completely inside \(U^\circ\); and \(P_j\) and \(P_{j-2}\) have a common point in \(U^\circ\). So \(P_j\cap U^\circ\) and \(P_{j-2}\cap U^\circ\) lie entirely on the same side of \(\sigma_nP_{j-1}\).
- **Lemma 3.13**: if there exist \(g_1,g_2\in H_n^{x_1,-}\cap(\sigma_nP_j)^{x_1,-}\) separated by \(P_j\), then
  \[
  P_j\cap H_n^{x_1,-}=P_j\cap(\sigma_nP_j)^{x_1,-}.
  \]
- **Lemma 3.14**: for \(j=1,\dots,i\), \(P_j\mathbin{\overset{\circ}{\cap}}P_{j-1}\subseteq H_n^{x_1,-}\). For \(j=1\) it uses Lemma 3.5 and Lemma 3.13; for \(j\ge2\) it proceeds by induction on \(j\), using Lemma 3.12 and the identity (equation (3.7), for \(g_\pm\in P_{j-1}\))
  \[
  \langle g_+,\sigma_n\alpha_{j-1}\rangle\langle g_-,\sigma_n\alpha_{j-1}\rangle
  =4B(\alpha_{j-1},\alpha_H)^2\langle g_+,\alpha_H\rangle\langle g_-,\alpha_H\rangle .
  \]
- **Final step.** Since \(P_i\in\mathfrak{B}_\sigma\), by Lemma 2.15 and Lemma 3.7, \(P_i\) separates \(e_{n-1}C\) and \(\sigma_nx_1C\), and both chambers lie in \(H_n^{x_1,-}\cap(\sigma_nP_i)^{x_1,-}\). By Lemma 3.13, \(P_i\cap H_n^{x_1,-}=P_i\cap(\sigma_nP_i)^{x_1,-}\). Combined with Lemma 3.14, \(P_i\mathbin{\overset{\circ}{\cap}}P_{i-1}\) contains a point \(g\in P_{i-1}\) that \(\sigma_nP_i\) separates from \(x_1C\). Moreover, \(x_1C\) and \(x_nC\) lie on the same side of \(\sigma_nP_i\) (Lemma 3.7(2)), while \(P_{i-1}\) separates \(x_1C\) and \(x_nC\) (Lemma 3.3(3)). By Lemma 2.11, \(P_{i-1}\mathbin{\overset{\circ}{\cap}}\sigma_nP_i\neq\varnothing\), contradicting the choice of the chain.

## Intuition

The roles of \(\mathfrak{B}_\sigma\) and \(\mathfrak{A}_0\) are dual:

- the walls of \(\mathfrak{A}_0\), if **not reflected**, would break \(\mathbf{U}(n)\);
- the walls of \(\mathfrak{B}_\sigma\), if **reflected**, would break \(\mathbf{U}(n)\), because the reflected \(\sigma_nP\) separates \(x_1C\) and \(e_nC\).

That the first layer causes no conflict is easy (Lemma 3.6). The difficulty lies in the propagation layers: \(\mathfrak{A}_i\) (\(i\ge1\)) is forced to be reflected only because it “fails to intersect \(\sigma_n(\mathfrak{A}_{i-1})\)”, a reason that has nothing to do with \(\mathbf{U}(n)\). Proposition 3.11 says that “the walls forced to be reflected” and “the walls that must not be reflected” never overlap. The paper calls its proof “much more involved than all the above lemmas”, and it occupies §3.4 on its own.

**The picture for Lemma 3.13.** \(\sigma_n\) fixes \(H_n\) pointwise, so \(H_n\cap P_j=H_n\cap\sigma_nP_j\). The three walls \(H_n\), \(P_j\), \(\sigma_nP_j\) turn around one and the same subspace of codimension 2, like the pages of a book around its spine. Inside \(P_j\), \(H_n\) and \(\sigma_nP_j\) cut \(P_j\) into two halves along the same “spine”; the points \(g_1,g_2\) in the hypothesis guarantee that the half “away from \(x_1C\)” is the same half for both (Figure 9 of the paper).

**The picture for Lemma 3.14.** The intersection points of consecutive walls of the chain all lie on the side of \(H_n\) away from \(x_1C\) (Figures 10, 11).

**The picture for the final step** (Figure 12): if \(P_i\in\mathfrak{B}_\sigma\), Lemma 3.13 makes “away from \(x_1C\)” with respect to \(H_n\) and with respect to \(\sigma_nP_i\) the same thing on \(P_i\). So \(P_i\mathbin{\overset{\circ}{\cap}}P_{i-1}\) is cut off by \(\sigma_nP_i\) on the side opposite to \(x_1C\), while \(P_{i-1}\) passes between \(x_1C\) and \(x_nC\). This forces \(P_{i-1}\) and \(\sigma_nP_i\) to intersect in \(U^\circ\), which is exactly what the chain forbids.

## Examples

**An example with \(\mathfrak{B}_\sigma\) nonempty.** Take \(A_2\), \(x=st\), the reduced expression \(y=sts\), and \(I=(2,3)\) (the term \(\xi^2T_{sts}\) in \(T_{st}T_{sts}\)). Then \(x_1=sts\), \(x_2=ts\), \(H_1=H_{\alpha_s}\), \(H_2=H_{\alpha_s+\alpha_t}\), \(\sigma_2=sts\), \(e_2=st\).

- \(\sigma_2H_{\alpha_s}=H_{\alpha_t}\). It separates \(w_0C\) and \(stC\): \(w_0\alpha_t=-\alpha_s\) is negative, and \((st)^{-1}\alpha_t=ts\alpha_t=\alpha_s\) is positive. So \(\mathfrak{B}_\sigma=\{H_{\alpha_s}\}\).
- \(H_{\alpha_s}\) itself does not separate \(w_0C\) and \(stC\) (\(w_0\alpha_s=-\alpha_t\) and \(ts\alpha_s=-(\alpha_s+\alpha_t)\) are both negative), so \(\mathfrak{A}=\varnothing\) and \(\mathfrak{Q}_2=\{H_{\alpha_s},H_{\alpha_s+\alpha_t}\}\).

If one wrongly reflected \(H_{\alpha_s}\) to \(H_{\alpha_t}\), the resulting \(\{H_{\alpha_t},H_{\alpha_s+\alpha_t}\}\) would violate \(\mathbf{U}(2)\).

**The other direction.** In Example 2 of [[repair-construction]] (affine \(\widetilde A_2\)), for \(n=3\) the set \(\mathfrak{A}\) is the whole of \(\mathfrak{Q}_2\), so Proposition 3.11 requires \(\mathfrak{B}_\sigma=\varnothing\); a direct computation confirms this.

(Both examples were computed directly from the definitions for this page; they are not taken from the paper.)

## Role in the problem

It is the only missing link in the third case (\(P\in\sigma_n(\mathfrak{A})\), i.e. \(\sigma_nP\in\mathfrak{A}\)) of \(\mathbf{S}(n)\) and \(\mathbf{U}(n)\) in Theorem 3.1.

**In \(\mathbf{S}(n)\):**

- (a) by Proposition 3.11, \(\sigma_nP\notin\mathfrak{B}_\sigma\), i.e. \(P\) does not separate \(x_1C\) and \(e_nC\);
- (b) by \(\mathbf{U}(n-1)\), \(\sigma_nP\) does not separate \(x_1C\) and \(e_{n-1}C\); applying \(\sigma_n\), \(P\) does not separate \(\sigma_nx_1C\) and \(e_nC\);
- (c) by (a)(b), \(x_1C\) and \(\sigma_nx_1C\) lie on the same side of \(P\);
- (d) by Lemma 3.3(3), \(\sigma_nP\) separates \(x_1C\) and \(x_nC\); applying \(\sigma_n\) (\(\sigma_nx_n=x_ns_{i_n}\)), \(P\) separates \(\sigma_nx_1C\) and \(x_ns_{i_n}C\);
- by (c)(d), \(P\) separates \(x_1C\) and \(x_ns_{i_n}C\).

**In \(\mathbf{U}(n)\):** (a) is itself the required conclusion.

Without this proposition, the induction cannot be closed at step \(n\), and [[chen-hu-thm-1-4]] would not follow. The project report proof-strategy.md lists it as the technical core of Theorem 1.4.

## Common pitfalls

- \(\mathfrak{B}_\sigma\) is not “the walls that are moved” but “the walls that would cause trouble if moved”. The proposition says that none of them lies in \(\mathfrak{A}\).
- Only the third cases of \(\mathbf{S}(n)\) and \(\mathbf{U}(n)\) use it; \(\mathbf{C}(n)\) and \(\mathbf{I}(n)\) do not depend on it.
- The proof uses only the convexity of \(U^\circ\), the linear algebra of reflections and the relative positions of chambers; it uses no classification information about Coxeter groups.

## Sources

- Chen–Hu v10 Proposition 3.11, equations (3.3)–(3.8), Lemma 3.6, Lemma 3.7.
- Chen–Hu v10 §3.4: Lemmas 3.12–3.14 and the proof of the proposition, Figures 8–12.
- Chen–Hu v10 §3.3.3: the proofs of \(\mathbf{S}(n)\) and \(\mathbf{U}(n)\).
- Project report proof-strategy.md §5–6.
