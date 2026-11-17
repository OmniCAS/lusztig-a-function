## Statement

(Chen–Hu Lemma 2.6) If \(|S|<\infty\), then

\[
\mathcal{C}ol=\{c\in\mathbb{R} : |c|<1,\ c=B(\alpha,\beta)\ \text{for some}\ \alpha,\beta\in\Phi^+\}
\]

is a finite set.

The proof in the paper: every positive root \(\alpha\) can be written as \(\alpha=w^{-1}\alpha_s\) (definition of the [[root-system]]), so \(B(\alpha,\beta)=B(\alpha_s,w\beta)\); and Björner–Brenti Proposition 4.5.5 asserts that \(\{B(\alpha_s,\gamma): s\in S,\ \gamma\in\Phi,\ |B(\alpha_s,\gamma)|<1\}\) is finite when \(|S|\) is finite.

## Intuition

\(|B(\alpha,\beta)|<1\) means that \(\sigma_\alpha,\sigma_\beta\) generate a finite dihedral group ([[dihedral-criterion]]), and in a Coxeter group of finite rank the finite dihedral subgroups “cannot be too large”. Here is a way of understanding this that can be read off from Chen–Hu §2.1 itself (it is not the route of the paper's proof):

1. the averaging argument of Lemma 2.5 gives a point \(\bar f\in U^\circ\) fixed by \(\sigma_\alpha,\sigma_\beta\);
2. \(\bar f\) lies on some face \(wC_I\), whose stabilizer is \(wW_Iw^{-1}\), and \(W_I\) is finite by [[finite-stabilizer]];
3. so the order \(2m'\) of \(\langle\sigma_\alpha,\sigma_\beta\rangle\) is at most \(M=\max\{|W_I| : I\ \text{spherical}\}\);
4. on the plane, where \(B\) is positive definite, the mirrors of a dihedral group of order \(2m'\) are equally spaced at angle \(\pi/m'\), so \(B(\alpha,\beta)=\pm\cos(k\pi/m')\).

Hence \(\mathcal{C}ol\subseteq\{\pm\cos(k\pi/n): n\le M/2,\ 0<k<n\}\), which is finite.

## Examples

- **A₂**: \(B(\alpha_s,\alpha_t)=-\tfrac12\), \(B(\alpha_s,\alpha_s+\alpha_t)=B(\alpha_t,\alpha_s+\alpha_t)=\tfrac12\), so \(\mathcal{C}ol=\{\pm\tfrac12\}\).
- **I₂(m)**: \(\mathcal{C}ol=\{\cos(d\pi/m): 1\le d\le m-1\}\), \(m-1\) values in all.
- **Ã₁**: all pairs of distinct positive roots have \(|B|=1\), so \(\mathcal{C}ol=\varnothing\).
- **Ã₂**: the positive roots have the form \(\pm\alpha+k\delta\) (\(\alpha\) a root of A₂), \(B(\pm\alpha+k\delta,\pm\beta+j\delta)=\pm B(\alpha,\beta)\), so \(\mathcal{C}ol=\{\pm\tfrac12\}\), even though \(\Phi^+\) is infinite.
- **Example 5.3**: the paper computes \(B(\alpha_1,\beta_i)\in\{0,-\tfrac{\sqrt3}{2}\}\) (\(\beta_i\) the positive roots of the A₃ subsystem).

## Role in the problem

It provides Ramsey's theorem with a **finite number of colours** \(m=|\mathcal{C}ol|\): view an intersecting set as a complete graph, and colour the edge \(\{P,Q\}\) with \(B(\alpha_P,\alpha_Q)\in\mathcal{C}ol\). The \(m\) in the bound \(|\mathfrak{Q}|<R(r+2;m)\) of Theorem 1.5 is exactly this number ([[ramsey-gram]], [[chen-hu-thm-1-5]]). Without finiteness, the Ramsey argument could not even start.

## Common pitfalls

- \(\mathcal{C}ol\) contains negative values; it is not the set of “cosines \(\cos(\pi/m_{st})\)”, but the set of those inner products of pairs of positive roots that fall in \((-1,1)\).
- Finite rank cannot be dropped; in infinite rank the \(m_{st}\) can be unbounded, and there can be infinitely many cosine values.
- \(\mathcal{C}ol\) being finite does not mean that intersecting sets are bounded — the latter also needs the rank argument for Gram matrices.

## Sources

- Chen–Hu, arXiv:2503.06432v10, Lemma 2.6 and its proof; §4 (use of the colour set \(\mathcal{C}ol\)); Example 5.3.
- Björner–Brenti 2005, Proposition 4.5.5 (cited by Chen–Hu).
- The argument in “Intuition” above uses the description of face stabilizers in Chen–Hu v10 §2.1, Lemma 2.3, and the proof of Lemma 2.5.
