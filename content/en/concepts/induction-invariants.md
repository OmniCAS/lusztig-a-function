## Statement

**Theorem 3.1** (Chen–Hu v10). Fix \(x,y\in W\), a reduced expression \(y=s_1\cdots s_k\), and \(1\le i_1<\cdots<i_p\le k\) satisfying (1.3). The notation \(x_n,\sigma_n,H_n,e_n\) is as in [[chamber-path]]. Then for each \(n=1,\dots,p\) there exists a subset \(\mathfrak{Q}_n\subseteq\mathfrak{P}\) satisfying:

- \(\mathbf{C}(n)\): \(|\mathfrak{Q}_n|=n\);
- \(\mathbf{I}(n)\): \(\mathfrak{Q}_n\) is an [[intersecting-set|intersecting set]];
- \(\mathbf{H}(n)\): \(H_n\in\mathfrak{Q}_n\);
- \(\mathbf{S}(n)\): for every \(P\in\mathfrak{Q}_n\), \(P\) separates \(x_1C\) and \(x_ns_{i_n}C\);
- \(\mathbf{U}(n)\): for every \(P\in\mathfrak{Q}_n\), \(P\) does not separate \(x_1C\) and \(e_nC\).

In particular, taking \(\mathfrak{Q}=\mathfrak{Q}_p\) gives Theorem 1.4.

Remark 3.2 explains the letters: C, I, H, S, U stand for cardinality, intersecting, the letter H in \(H_n\), separate, and unilateral (one-sided), respectively. The paper stresses that what is really needed is \(\mathbf{C}(n)\) and \(\mathbf{I}(n)\); the other three are control quantities that ensure the induction can proceed.

### Where each property is proved

**\(n=1\).** \(\mathbf{C}(1)\) and \(\mathbf{H}(1)\) force \(\mathfrak{Q}_1=\{H_1\}\). \(\mathbf{I}(1)\) follows from Remark 2.9(1), \(\mathbf{S}(1)\) from Lemma 2.14, and \(\mathbf{U}(1)\) from Corollary 2.16.

**\(n\ge2\).** Set \(\mathfrak{Q}_n=\sigma_n(\mathfrak{A})\cup\mathfrak{B}\cup\{H_n\}\) ([[repair-construction]]).

- \(\mathbf{H}(n)\): by definition.
- \(\mathbf{C}(n)\): Lemma 3.8 gives \(\sigma_n(\mathfrak{A}_i)\cap\mathfrak{Q}_{n-1}=\varnothing\), and Lemma 3.3(1) gives \(H_n\notin\mathfrak{Q}_{n-1}\). So the three parts are pairwise disjoint, and \(|\mathfrak{Q}_n|=|\mathfrak{A}|+|\mathfrak{B}|+1=n\).
- \(\mathbf{I}(n)\): \(\sigma_n(\mathfrak{A})\) and \(\mathfrak{B}\) are each intersecting sets (by \(\mathbf{I}(n-1)\) and Remark 2.9(2)); that the two intersect pairwise with each other is a direct consequence of the closure definition of \(\mathfrak{A}\) (Lemma 3.9); \(H_n\) intersects pairwise with both (Lemmas 3.4, 3.10).
- \(\mathbf{S}(n)\), \(\mathbf{U}(n)\): verified separately in the three cases \(P=H_n\), \(P\in\mathfrak{B}\), \(P\in\sigma_n(\mathfrak{A})\); the third case requires [[prop-3-11]].

## Intuition

Using the indices of the paper, here is how the invariants at step \(n-1\) support step \(n\).

**\(\mathbf{S}\) is positional bookkeeping.** Since, by §2.3, “every wall is crossed only once”, \(\mathbf{S}(n-1)\) says that the walls of \(\mathfrak{Q}_{n-1}\) are all walls crossed by the gallery between \(x_1C\) and \(x_{n-1}s_{i_{n-1}}C\). Hence, for \(P\in\mathfrak{Q}_{n-1}\), \(P\) also separates \(x_1C\) and \(x_nC\), but does not separate the adjacent chambers \(x_nC\) and \(x_ns_{i_n}C\) (Lemma 3.3(2)(3)).

**\(\mathbf{U}\) guarantees that the new wall is new.** \(\mathbf{U}(n-1)\) says that \(x_1C\) and the “unfolded fundamental chamber” \(e_{n-1}C\) lie on the same side of every wall of \(\mathfrak{Q}_{n-1}\); and Lemma 2.15 says that the new wall \(H_n\) separates exactly these two chambers. So \(H_n\notin\mathfrak{Q}_{n-1}\) (Lemma 3.3(1)), which is what allows \(\mathbf{C}(n)\) to go up by 1.

**Together they give four quadrants.** For \(P\in\mathfrak{Q}_{n-1}\):

- \(x_1C\) and \(e_{n-1}C\) lie on the same side of \(P\) and on opposite sides of \(H_n\);
- \(x_nC\) and \(x_ns_{i_n}C\) lie on the same side of \(P\) and on opposite sides of \(H_n\);
- \(P\) separates \(x_1C\) and \(x_nC\).

The four chambers occupy exactly the four quadrants cut out by \(P\) and \(H_n\). By Lemma 2.12 ([[separation-lemmas]]), \(P\mathbin{\overset{\circ}{\cap}}H_n\neq\varnothing\) (Lemma 3.4). This is why the new wall always intersects the old ones.

**\(\mathbf{H}\)** keeps the current wall in the set; in the verification of \(\mathbf{S}(n)\) and \(\mathbf{U}(n)\), Case 1 (\(P=H_n\)) is handled directly by Lemma 2.14 and Corollary 2.16.

## Examples

Continuing the example of [[chamber-path]]: \(A_2\), \(x=y=w_0=sts\), \(I=\{1,2,3\}\).

- \(\mathfrak{Q}_1=\{H_{\alpha_t}\}\).
- \(n=2\): \(e_2C=tsC\). \(H_{\alpha_t}\) does not separate \(w_0C\) and \(tsC\), because \(w_0\alpha_t=-\alpha_s\) and \(st\alpha_t=-(\alpha_s+\alpha_t)\) are both negative roots. So \(\mathfrak{A}_0=\varnothing\), no wall needs to be reflected, and \(\mathfrak{Q}_2=\{H_{\alpha_t},H_{\alpha_s+\alpha_t}\}\).
- Checking \(\mathbf{S}(2)\): \(x_2s_{i_2}=st\cdot t=s\). Both walls separate \(w_0C\) and \(sC\): \(s\alpha_t=\alpha_s+\alpha_t\) and \(s(\alpha_s+\alpha_t)=\alpha_t\) are positive, while \(w_0\) sends both to negative roots.
- Checking \(\mathbf{U}(2)\): \(st(\alpha_s+\alpha_t)=-\alpha_s\) is negative, the same side as \(w_0\).
- \(n=3\): \(e_3=w_0\), \(\mathbf{U}(3)\) holds automatically, and \(\mathfrak{Q}_3\) consists of all three walls.

In this finite-type example no wall is reflected. For an example where repair is really needed (affine \(\widetilde A_2\)), see [[repair-construction]].

## Role in the problem

Theorem 3.1 is a strengthened version of [[chen-hu-thm-1-4]]. Instead of constructing an intersecting set of size \(p\) directly, the paper maintains five invariants and constructs \(\mathfrak{Q}_1,\dots,\mathfrak{Q}_p\) step by step. The information about Bruhat descents, once translated by [[chamber-path]], is stored in the two separation conditions \(\mathbf{S}\) and \(\mathbf{U}\), and at each step is converted into the intersection of the new wall with the old ones.

## Common pitfalls

- \(\mathbf{S}(n)\) and \(\mathbf{U}(n)\) are not part of the intersection property; they are positional bookkeeping. Without them, none of Lemmas 3.3, 3.4, 3.5 at the next step could be proved.
- \(\mathfrak{Q}_n\) is in general not \(\{H_1,\dots,H_n\}\), and \(\mathfrak{Q}_{n-1}\) need not be a subset of \(\mathfrak{Q}_n\): the reflected walls are replaced by their mirror images.
- The invariants depend only on \((W,S)\), \(x\), \(y\), the reduced expression and \(I\); they do not involve the weight function \(L\).

## Sources

- Chen–Hu v10 Theorem 3.1, Remark 3.2.
- Chen–Hu v10 §3.1 (\(n=1\) and the construction), §3.2 (Lemmas 3.3–3.7), §3.3 (the proofs of \(\mathbf{C},\mathbf{I},\mathbf{S},\mathbf{U}\), Lemmas 3.8–3.10).
- Project reports proof-strategy.md §4–5, definitions-and-theorems.md §8.
