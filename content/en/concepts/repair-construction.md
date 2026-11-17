## Content

Let \(n\ge2\), and suppose \(\mathfrak{Q}_{n-1}\) already satisfies \(\mathbf{C},\mathbf{I},\mathbf{H},\mathbf{S},\mathbf{U}(n-1)\) ([[induction-invariants]]). Chen–Hu v10 §3.1 splits \(\mathfrak{Q}_{n-1}\) as \(\mathfrak{A}\sqcup\mathfrak{B}\) and sets (equation (3.1))

\[
\mathfrak{Q}_n=\sigma_n(\mathfrak{A})\cup\mathfrak{B}\cup\{H_n\},
\]

where \(\sigma_n\) is the reflection in the new wall \(H_n\). \(\mathfrak{A}\) is defined in layers:

\[
\mathfrak{A}_0:=\{P\in\mathfrak{Q}_{n-1}:\ P\ \text{separates}\ x_1C\ \text{and}\ e_nC\},
\]

\[
\mathfrak{A}_{i+1}:=\{P\in\mathfrak{Q}_{n-1}\setminus(\mathfrak{A}_0\sqcup\cdots\sqcup\mathfrak{A}_i):\ P\ \text{does not intersect}\ \sigma_n\mathfrak{A}_i\ \text{pairwise}\}.
\]

Since the empty set intersects pairwise with every wall, once some \(\mathfrak{A}_l=\varnothing\), all later layers are empty; \(\mathfrak{Q}_{n-1}\) is finite, so such an \(l\) exists. Finally (equation (3.2))

\[
\mathfrak{A}:=\mathfrak{A}_0\sqcup\cdots\sqcup\mathfrak{A}_{l-1},\qquad
\mathfrak{B}:=\mathfrak{Q}_{n-1}\setminus\mathfrak{A},\qquad
\mathfrak{Q}_n:=\sigma_n(\mathfrak{A})\cup\mathfrak{B}\cup\{H_n\}.
\]

For \(n=1\), \(\mathfrak{Q}_1=\{H_1\}\).

**Why \(\{H_1,\dots,H_p\}\) cannot be taken directly.** The walls crossed at the deleted steps need not intersect pairwise (Example 1 below). The paper therefore constructs \(\mathfrak{Q}_n\) step by step, and points out that even “reflecting only \(\mathfrak{A}_0\)” is not enough: \(\sigma_n(\mathfrak{A}_0)\cup(\mathfrak{Q}_{n-1}\setminus\mathfrak{A}_0)\cup\{H_n\}\) may fail \(\mathbf{I}(n)\), because \(\sigma_n(\mathfrak{A}_0)\) may fail to intersect the remaining walls (Example 2).

**What the paper proves.**

- \(\mathbf{C}(n)\): Lemma 3.8 and Lemma 3.3(1).
- \(\mathbf{I}(n)\): Lemma 3.9 and Lemma 3.10.
- \(\mathbf{S}(n)\), \(\mathbf{U}(n)\): these need [[prop-3-11]], i.e. \(\mathfrak{B}_\sigma\subseteq\mathfrak{B}\).

## Intuition

**Which walls must be reflected.** The walls of \(\mathfrak{A}_0\) separate \(x_1C\) and \(e_nC\); keeping them would break \(\mathbf{U}(n)\).

**Why reflect with \(\sigma_n\).** \(\sigma_n\) swaps \(e_{n-1}C\) and \(e_nC\). \(\mathbf{U}(n-1)\) says that \(P\) does not separate \(x_1C\) and \(e_{n-1}C\); with the help of Lemma 2.13 one shows that \(\sigma_n x_1C\) and \(x_1C\) lie on the same side of \(P\), so the reflected wall \(\sigma_nP\) does not separate \(x_1C\) and \(e_nC\) (Lemma 3.5(2)). The reflection also preserves the intersection relation and fixes \(H_n\), so \(\sigma_n(\mathfrak{A})\) still intersects pairwise internally and intersects \(H_n\) (Lemma 3.10).

**Propagation.** \(\sigma_n(\mathfrak{A}_0)\) may fail to intersect some of the remaining walls. \(\mathbf{I}(n)\) forces these walls to be reflected as well (\(\mathfrak{A}_1\)); the reflected \(\sigma_n(\mathfrak{A}_1)\) may in turn conflict with other walls (\(\mathfrak{A}_2\)), and so on until no conflict is left. The paper points out that every \(\mathfrak{A}_i\) is forced by \(\mathbf{U}(n)\) and \(\mathbf{I}(n)\).

**The size is preserved.** \(\sigma_n(\mathfrak{A}_i)\) is disjoint from \(\mathfrak{Q}_{n-1}\) (Lemma 3.8): for \(i=0\) by Lemma 3.5(2) and \(\mathbf{U}(n-1)\); for \(i\ge1\), if \(\sigma_nP\in\mathfrak{Q}_{n-1}\), it would fail to intersect some wall of \(\mathfrak{A}_{i-1}\), contradicting \(\mathbf{I}(n-1)\).

**The geometric picture.** Figure 5 of the paper shows the partition of \(\mathfrak{Q}_{n-1}\): a string \(\mathfrak{A}_0,\mathfrak{A}_1,\dots,\mathfrak{A}_{l-1}\) makes up \(\mathfrak{A}\), the rest is \(\mathfrak{B}\), and \(\mathfrak{B}_\sigma\) lies inside \(\mathfrak{B}\). Figure 6 (Lemma 3.5) can be described as follows:

- \(H_n\) is horizontal, and \(P\in\mathfrak{A}_0\) and \(\sigma_nP\) cross it obliquely, symmetric with respect to \(H_n\);
- \(x_1C\) and \(e_nC\) are above \(H_n\), their mirror images \(\sigma_nx_1C\) and \(e_{n-1}C\) are below, and \(x_nC\) and \(x_ns_{i_n}C\) lie right against \(H_n\) on its two sides;
- \(P\) separates \(\{x_1C,\sigma_nx_1C,e_{n-1}C\}\) from \(\{x_nC,x_ns_{i_n}C,e_nC\}\);
- \(\sigma_nP\) separates \(\{x_1C,\sigma_nx_1C,e_nC\}\) from \(\{x_nC,x_ns_{i_n}C,e_{n-1}C\}\).

One sees that the reflected wall \(\sigma_nP\) satisfies \(\mathbf{U}(n)\) and still separates \(x_1C\) and \(x_ns_{i_n}C\).

## Examples

The following two examples were computed directly from the definitions in the geometric representation for this page, and can be checked by hand step by step; they are not taken from the paper.

Setting: affine \(\widetilde A_2\), with generators \(r,s,t\) and \(m=3\) for each pair, \(\delta=\alpha_r+\alpha_s+\alpha_t\) (\(B(\delta,\cdot)=0\)). On the slice \(\langle f,\delta\rangle=1\), the wall \(H_{\beta+k\delta}\) is the line \(\langle f,\beta\rangle=-k\); two walls intersect if and only if the lines are not parallel ([[pairwise-intersection]]).

**Example 1: \(\{H_1,H_2,H_3\}\) is not an intersecting set.** Take \(x=rsrtr\), the reduced expression \(y=trtst\), and \(I=(1,3,5)\). The three length decreases are, in order, \(\ell(rsrtr\cdot t)=4<5\), \(\ell(rsrt\cdot t)=3<4\), \(\ell(rsrts\cdot t)=4<5\). One computes

\[
H_1=H_{\alpha_s},\qquad H_2=H_{\delta+\alpha_r},\qquad H_3=H_{\delta-\alpha_s}.
\]

\(B(\alpha_s,\delta-\alpha_s)=-1\), so \(H_1\) and \(H_3\) do not intersect in \(U^\circ\): on the slice they are the parallel lines \(\langle f,\alpha_s\rangle=0\) and \(\langle f,\alpha_s\rangle=1\).

The construction proceeds as follows: for \(n=2\), \(\mathfrak{A}_0=\{H_1\}\), and \(H_1\) is replaced by \(\sigma_2H_1=H_{\delta+\alpha_r+\alpha_s}\); for \(n=3\), \(\mathfrak{A}=\varnothing\). The result is

\[
\mathfrak{Q}_3=\{H_{\delta+\alpha_r+\alpha_s},\ H_{\delta+\alpha_r},\ H_{\delta-\alpha_s}\},
\]

and the directions \(\alpha_r+\alpha_s,\ \alpha_r,\ \alpha_s\) of the three lines are pairwise distinct, so this is indeed an intersecting set. The new wall \(H_{\delta+\alpha_r+\alpha_s}\) is exactly the wall crossed by the gallery at step 2 (the undeleted letter \(s_2=r\)).

**Example 2: the propagation layer \(\mathfrak{A}_1\neq\varnothing\).** Take the same \(x=rsrtr\), the reduced expression \(y=trsts\), and \(I=(1,4,5)\). Now \(H_1=H_{\alpha_s}\), \(H_2=H_{\alpha_r+\alpha_s}\), \(H_3=H_{\delta+\alpha_r}\).

- \(n=2\): no wall is reflected, \(\mathfrak{Q}_2=\{H_{\alpha_s},H_{\alpha_r+\alpha_s}\}\).
- \(n=3\): \(\mathfrak{A}_0=\{H_{\alpha_s}\}\), \(\sigma_3H_{\alpha_s}=H_{\delta+\alpha_r+\alpha_s}\). This is parallel to the remaining wall \(H_{\alpha_r+\alpha_s}\) (inner product 1), so \(\mathfrak{A}_1=\{H_{\alpha_r+\alpha_s}\}\), and the latter is reflected to \(\sigma_3H_{\alpha_r+\alpha_s}=H_{\delta-\alpha_s}\).

In the end \(\mathfrak{Q}_3=\{H_{\delta+\alpha_r+\alpha_s},H_{\delta-\alpha_s},H_{\delta+\alpha_r}\}\).

Note that in this example \(\{H_1,H_2,H_3\}\) is itself an intersecting set (directions \(\alpha_s,\alpha_r+\alpha_s,\alpha_r\)), but the construction still has to reflect walls in order to satisfy \(\mathbf{U}(3)\).

## Role in the problem

This construction produces the intersecting set \(\mathfrak{Q}_p\) needed for [[chen-hu-thm-1-4]]. Its most delicate point is settled by [[prop-3-11]].

Let \(\mathfrak{B}_\sigma:=\{P\in\mathfrak{Q}_{n-1}:\sigma_nP\ \text{separates}\ x_1C\ \text{and}\ e_nC\}\). These walls, once reflected, would break \(\mathbf{U}(n)\). The propagation layers \(\mathfrak{A}_i\) (\(i\ge1\)) are forced to be reflected only for the sake of intersection, and a priori they might drag in walls of \(\mathfrak{B}_\sigma\). Proposition 3.11 says that this does not happen.

In the proof of \(\mathbf{S}(n)\), for \(P\in\sigma_n(\mathfrak{A})\), Proposition 3.11 gives “\(P\) does not separate \(x_1C\) and \(e_nC\)”. From this one deduces further that \(x_1C\) and \(\sigma_nx_1C\) lie on the same side of \(P\), and finally that \(P\) separates \(x_1C\) and \(x_ns_{i_n}C\). In the proof of \(\mathbf{U}(n)\), it is directly the required conclusion. For the detailed derivation see [[prop-3-11]].

## Common pitfalls

- \(\mathfrak{A}\) is not just \(\mathfrak{A}_0\); the propagation layers are necessary (Example 2).
- \(\mathfrak{Q}_n\) is not “\(\mathfrak{Q}_{n-1}\) plus one wall”: some of the old walls are replaced by their mirror images.
- The reflection of walls is driven by \(\mathbf{U}(n)\), not only by the intersection property.
- In the parallel construction \(\mathcal{Q}'=\mathcal{A}\cup s\mathcal{B}\cup\{\alpha_s\}\) of Appendix B, it is \(\mathcal{B}\) that is reflected and \(\mathcal{A}\) that is kept: the roles of the letters are the opposite of those here ([[appendix-b-theorem]]).

## Sources

- Chen–Hu v10 §3.1: equations (3.1)–(3.2) and the remark that “reflecting only \(\mathfrak{A}_0\) is not enough”, Figure 5.
- Chen–Hu v10 §3.2–3.3: Lemmas 3.3–3.10, Figure 6 (Lemma 3.5). Remark 3.2 is only a mnemonic for the five letters.
- Project report proof-strategy.md §3–5.
