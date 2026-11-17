## Content

Fix \(x,y\in W\), a reduced expression \(y=s_1\cdots s_k\), and an admissible deletion sequence \(1\le i_1<\cdots<i_p\le k\) satisfying (1.3) ([[deletion-sequence]]). Chen–Hu v10 §2.3 introduces the notation (\(1\le n\le p\))

\[
x_n:=xs_1s_2\cdots s_{i_n-1},\qquad
\sigma_n:=x_ns_{i_n}x_n^{-1},\qquad
e_n:=\sigma_n\cdots\sigma_1,\quad e_0:=e,
\]

and \(H_n\in\mathfrak{P}\) is the wall of the reflection \(\sigma_n\). In \(x_n\) no letter is deleted; \(\sigma_n\) is the reflection that sends \(x_nC\) to \(x_ns_{i_n}C\), and \(H_n=x_nH_{\alpha_{s_{i_n}}}\) is the wall between these two chambers.

**Gallery.** Writing \(\widetilde{x}_j:=xs_1\cdots s_j\) (\(\widetilde{x}_0=x\)), one obtains the sequence of chambers

\[
xC=\widetilde{x}_0C,\ \widetilde{x}_1C,\ \dots,\ \widetilde{x}_kC=xyC .
\]

By [[chamber-distance]] (Lemma 2.2), two adjacent chambers are separated by a single wall \(\widetilde{x}_{j-1}H_{\alpha_{s_j}}\). Since \(s_1\cdots s_k\) is reduced, the distance between \(\widetilde{x}_{j'}C\) and \(\widetilde{x}_jC\) (\(j'<j\)) is exactly \(j-j'\), and the walls separating them are exactly \(\widetilde{x}_{j'}H_{\alpha_{s_{j'+1}}},\dots,\widetilde{x}_{j-1}H_{\alpha_{s_j}}\). So every wall is crossed only once: on one side of \(\widetilde{x}_{j-1}H_{\alpha_{s_j}}\) lie \(xC,\dots,\widetilde{x}_{j-1}C\), and on the other side \(\widetilde{x}_jC,\dots,xyC\).

This gives three conclusions:

- **Lemma 2.14.** For each \(n\), \(x_1C\) and \(x_nC\) lie on the same side of \(H_n\), and \(x_ns_{i_n}C\) lies on the other side.
- **Lemma 2.15.** For each \(n\), \(H_n\) separates \(x_1C\) and \(e_{n-1}C\).
- **Corollary 2.16.** \(x_1C\) and \(e_nC\) lie on the same side of \(H_n\). This is because \(\sigma_n\) swaps \(e_{n-1}C\) and \(e_nC\).

**Key points of the proof of Lemma 2.15.** Let \(x'_n\) be the right-hand side of (1.3), i.e. the element obtained by deleting \(s_{i_1},\dots,s_{i_{n-1}}\), just before \(s_{i_n}\) is read. (1.3) says \(x'_ns_{i_n}<x'_n\), which by Lemma 2.2(3) is equivalent to “\(x'_nH_{\alpha_{s_{i_n}}}\) separates \(C\) and \(x'_nC\)”. Applying \(e_{n-1}\) and using the identity

\[
e_{n-1}x'_n=x_n
\]

(induction on \(n\) suffices; the key step is \(\sigma_{n-1}x_{n-1}=x_{n-1}s_{i_{n-1}}\)), one gets “\(H_n\) separates \(e_{n-1}C\) and \(x_nC\)”. By Lemma 2.14, \(x_1C\) and \(x_nC\) lie on the same side of \(H_n\), so \(H_n\) separates \(x_1C\) and \(e_{n-1}C\).

## Intuition

The actual path after deletions is “folded”: at each deletion, the path is reflected back at the corresponding wall. \(e_{n-1}\) unfolds the first \(n-1\) folds, so that the actual path coincides with the gallery in which no letter is deleted, and the fundamental chamber \(C\) is moved accordingly to \(e_{n-1}C\).

The algebraic condition “the \(n\)-th deletion takes place at a descent” thereby becomes a purely geometric one:

- **\(H_n\) separates \(x_1C\) and \(e_{n-1}C\)** (Lemma 2.15);
- after the reflection, **\(x_1C\) and \(e_nC\) lie on the same side of \(H_n\)** (Corollary 2.16).

These two opposite positional relations drive the whole induction ([[induction-invariants]]).

## Examples

Take \(A_2\), \(x=y=w_0=sts\), \(I=\{1,2,3\}\), i.e. the \(\xi^3\) term in the example on [[deletion-sequence]]. The gallery is \(w_0C\to stC\to sC\to C\).

- \(x_1=sts\), \(x_2=st\), \(x_3=s\);
- \(H_1=H_{\alpha_t}\), \(H_2=H_{\alpha_s+\alpha_t}\), \(H_3=H_{\alpha_s}\) (for example \(x_2\alpha_t=st\alpha_t=-(\alpha_s+\alpha_t)\));
- \(\sigma_1=t\), \(\sigma_2=sts\), \(\sigma_3=s\); \(e_1=t\), \(e_2=ts\), \(e_3=sts\).

The side of \(H_\alpha\) on which the chamber \(wC\) lies is determined by the sign of \(w^{-1}\alpha\). With this, we check Lemma 2.15:

- \(n=2\): \(H_{\alpha_s+\alpha_t}\) separates \(w_0C\) and \(tC\), because \(w_0^{-1}(\alpha_s+\alpha_t)=-(\alpha_s+\alpha_t)\) is negative, while \(t(\alpha_s+\alpha_t)=\alpha_s\) is positive.
- \(n=3\): \(H_{\alpha_s}\) separates \(w_0C\) and \(tsC\), because \(w_0^{-1}\alpha_s=-\alpha_t\) is negative, while \((ts)^{-1}\alpha_s=st\alpha_s=\alpha_t\) is positive.

```widget folds
group: A2
mode: chenhu
x: sts
y: sts
path: FFF
unfold: true
caption: Figure: the unfolded view. The walker goes straight along the gallery \(w_0C\to stC\to sC\to C\) without deletions; at each deletion the “home” is reflected in that step's wall \(H_n\), to \(e_1C=tC\), \(e_2C=tsC\), \(e_3C=stsC\) in turn (green dots). The panel checks Lemma 2.15 for each \(n\); untick “unfolded view” to see the actual path with the deletions.
```

## Role in the problem

This section turns the descent condition (1.3) into relative positions of walls and chambers, and supplies all the geometric input of [[induction-invariants]] and the [[repair-construction]]:

- Lemma 2.15 implies \(H_n\notin\mathfrak{Q}_{n-1}\) (Lemma 3.3(1)), and together with \(\mathbf{U}(n-1)\) gives the four-quadrant configuration of Lemma 3.4 ([[separation-lemmas]]);
- Corollary 2.16 is the source of \(\mathbf{U}(1)\) and of Case 1 of \(\mathbf{U}(n)\);
- Lemma 2.14 is the source of \(\mathbf{S}(1)\) and of Case 1 of \(\mathbf{S}(n)\).

## Common pitfalls

- \(x_n\) is the position \(xs_1\cdots s_{i_n-1}\) on the gallery with no letter deleted, not the current element \(x'_n\) after the deletions; the two differ by \(e_{n-1}\).
- \(H_1,\dots,H_p\) are the walls crossed at the deleted steps; they need not intersect pairwise themselves, see [[repair-construction]].

## Sources

- Chen–Hu v10 §2.3: the notation, Lemma 2.14, Lemma 2.15, Corollary 2.16, Figure 4.
- Chen–Hu v10 Lemma 2.2: the chamber distance and the root criterion for descents.
