## Statement

The following four results are all in Chen–Hu v10 §2.2. “\(P\) separates \(f,g\)” means \(\langle f,\alpha_P\rangle\langle g,\alpha_P\rangle<0\); for subsets \(A,B\subseteq V^*\setminus P\), it means that \(A\) and \(B\) lie entirely on the two opposite sides of \(P\).

**Lemma 2.10 (zero lemma).** Let \(A\subseteq V^*\) be convex and \(P\in\mathfrak{P}\). If there are \(f_1,f_2\in A\) with \(\langle f_1,\alpha_P\rangle\langle f_2,\alpha_P\rangle\le0\) (in particular, if \(P\) separates \(f_1,f_2\)), then \(P\cap A\neq\varnothing\).

**Lemma 2.11.** Let \(f_1,f_2\in U^\circ\) and \(P,P'\in\mathfrak{P}\), with \(f_1,f_2\notin P\cup P'\). If

1. \(P'\) separates \(f_1,f_2\), while \(P\) does not;
2. there is \(g\in P'\cap U^\circ\) such that \(P\) separates \(g\) and \(\{f_1,f_2\}\),

then \(P\mathbin{\overset{\circ}{\cap}}P'\neq\varnothing\).

**Lemma 2.12 (four-quadrant criterion).** Let \(P,P'\in\mathfrak{P}\), and let \(f_1,f_2,g_1,g_2\in U^\circ\) all lie off \(P\cup P'\). If

1. \(P'\) separates \(f_1,f_2\), while \(P\) does not;
2. \(P'\) separates \(g_1,g_2\), while \(P\) does not;
3. \(P\) separates \(\{f_1,f_2\}\) and \(\{g_1,g_2\}\),

then \(P\mathbin{\overset{\circ}{\cap}}P'\neq\varnothing\).

**Lemma 2.13 (same side after reflection).** Let \(P,H\in\mathfrak{P}\) and \(f,g\in U^\circ\), with \(f,g\notin P\cup H\). If

1. \(f,g\) lie on the same side of \(H\);
2. \(f,g\) lie on opposite sides of \(P\);
3. \(f\) and \(\sigma_Hf\) lie on opposite sides of \(P\),

then \(g\) and \(\sigma_Hg\) lie on the same side of \(P\).

## Intuition

**Lemma 2.10** is just the intermediate value theorem: the linear function \(\langle\cdot,\alpha_P\rangle\) changes sign on the segment \([f_1,f_2]\subseteq A\).

**Lemma 2.11.** The intersection point \(h\) of \([f_1,f_2]\) with \(P'\) lies in the convex set \(U^\circ\), and lies on the same side of \(P\) as \(f_1,f_2\), while \(g\) lies on the other side. Both \(h\) and \(g\) lie in the convex set \(P'\cap U^\circ\), and one more application of Lemma 2.10 gives the conclusion.

**Lemma 2.12** says that the four points lie in the four “quadrants” cut out by \(P\) and \(P'\) (Figure 2 of the paper). It suffices to take the intersection point of \([g_1,g_2]\) with \(P'\) as the \(g\) of Lemma 2.11. In the affine picture, two parallel lines divide the plane into only three strips, and four quadrants cannot occur. So the four-quadrant configuration by itself forces the two walls to intersect, and since the four points all lie in the convex set \(U^\circ\), the intersection point lies in \(U^\circ\) as well.

**Lemma 2.13** comes from a one-line computation:

\[
\langle\sigma_Hf,\alpha_P\rangle=\langle f,\alpha_P\rangle-2B(\alpha_P,\alpha_H)\langle f,\alpha_H\rangle .
\]

Replacing \(\alpha_H,\alpha_P\) by their negatives if necessary, we may assume \(\langle f,\alpha_H\rangle>0\) and \(\langle f,\alpha_P\rangle>0\). Condition (3) forces \(B(\alpha_P,\alpha_H)>0\). For \(g\) we have \(\langle g,\alpha_H\rangle>0\) and \(\langle g,\alpha_P\rangle<0\), and substituting into the same formula gives \(\langle\sigma_Hg,\alpha_P\rangle<0\).

## Examples

Take the two simple walls \(P=H_{\alpha_s}\) and \(P'=H_{\alpha_t}\). The side of \(H_{\alpha}\) on which the chamber \(wC\) lies is determined by the sign of \(w^{-1}\alpha\); and \(w^{-1}\alpha_s\in\Phi^-\) if and only if \(s\) is a left descent of \(w\). Hence:

- writing the first sign for the side with respect to \(H_{\alpha_s}\) and the second for the side with respect to \(H_{\alpha_t}\), the chambers \(C\), \(sC\), \(tC\) lie in the three quadrants \((+,+)\), \((-,+)\), \((+,-)\) respectively;
- the fourth quadrant \((-,-)\) contains a chamber if and only if some \(w\) has both \(s,t\) as left descents. By the standard fact that a descent set generates a finite parabolic subgroup, this happens if and only if \(m_{st}<\infty\) (e.g. take \(w=w_{\{s,t\}}\)).

When \(m_{st}<\infty\), taking one point in each of the four chambers, Lemma 2.12 gives \(H_{\alpha_s}\mathbin{\overset{\circ}{\cap}}H_{\alpha_t}\neq\varnothing\), in agreement with Lemma 2.5. When \(m_{st}=\infty\), the fourth quadrant contains no chamber, and indeed the two walls do not intersect in \(U^\circ\).

## Role in the problem

These four results are all the geometric parts of the induction in [[induction-invariants]]:

- Lemma 2.12 is used in Lemma 3.4 (the new wall \(H_n\) intersects pairwise with \(\mathfrak{Q}_{n-1}\)): \(x_1C\), \(e_{n-1}C\), \(x_nC\), \(x_ns_{i_n}C\) lie exactly in the four quadrants of \(P\) and \(H_n\) (see [[chamber-path]]).
- Lemma 2.13 is used in Lemma 3.5 to locate the walls of \(\mathfrak{A}_0\) and their mirror images ([[repair-construction]]).
- Lemma 2.10 appears again and again in Lemmas 3.12–3.14 in the form “two points of a convex set are separated, hence there is an intersection”.
- Lemma 2.11 gives the contradiction in the last step of the proof of [[prop-3-11]].

## Common pitfalls

- The points in these lemmas are all taken in \(U^\circ\); the conclusion is intersection in \(U^\circ\), not merely in \(V^*\).
- Lemma 2.13 is not an intersection criterion; it decides on which side a reflected point lies.

## Sources

- Chen–Hu v10 Lemmas 2.10–2.13, Figures 1–3.
- Uses: the proofs of Chen–Hu v10 Lemma 3.4, Lemma 3.5, Lemmas 3.12–3.14 and Proposition 3.11.
