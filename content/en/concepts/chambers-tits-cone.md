## Definition

In \(V^*\) (notation as in [[root-hyperplanes]]), the **fundamental chamber** (Chen–Hu call it the dominant chamber) is

\[
C=\{f\in V^* : \langle f,\alpha_s\rangle>0\ \text{for all}\ s\in S\}.
\]

Its translates \(wC\) (\(w\in W\)) are called **chambers**. Classical facts:

- distinct chambers are disjoint, and \(w\mapsto wC\) is a bijection, i.e. \(W\) acts simply transitively on the chambers ([[group-action]]);
- each \(wC\) is an open simplicial cone, whose walls are the \(wH_{\alpha_s}\) (\(s\in S\)).

The closure \(\overline{C}\) decomposes into faces \(\overline{C}=\bigsqcup_{I\subseteq S}C_I\), where

\[
C_I=\{f : \langle f,\alpha_s\rangle=0\ (s\in I),\ \langle f,\alpha_s\rangle>0\ (s\notin I)\},
\]

and the stabilizer of \(f\in C_I\) is exactly the standard parabolic subgroup \(W_I\). The **Tits cone** is

\[
U=\bigcup_{w\in W}w\overline{C},
\]

and \(U^\circ\) denotes its interior (in the Euclidean topology). \(U\) and \(U^\circ\) are both \(W\)-stable convex cones, and \(\overline{C}\) is a fundamental domain for the action of \(W\) on \(U\) (every orbit meets \(\overline{C}\) in exactly one point).

## Intuition

Think of the root hyperplanes as walls: the chambers are then the rooms enclosed by the walls, and the elements of \(W\) correspond one-to-one to the rooms; a reduced word corresponds to a sequence of rooms that never turns back (a gallery). The Tits cone is the region tiled by all the closed rooms. For finite type the rooms fill the whole of \(V^*\); for infinite type \(U\) is only part of \(V^*\), and the points on the boundary (for example the origin for Ã₁) have infinite stabilizers. Chen–Hu speak of “intersecting” only inside \(U^\circ\); for the reason see [[finite-stabilizer]].

## Examples

We keep the coordinates \(f=a\,\omega_s+b\,\omega_t\).

**A₂**: \(C=\{a>0,b>0\}\); the three wall lines divide the plane into 6 chambers, corresponding to the 6 elements of \(W\); \(U=U^\circ=V^*\).

```widget chambers
group: A2
w: st
view: w
caption: Figure: the 6 chambers of \(A_2\) correspond to the 6 elements of \(W\) (each chamber shows its element). Click a chamber to see its reduced word and the gallery from \(C\) to it. \(\widetilde A_2\) shows the section of the Tits cone by the affine plane \(\langle f,\delta\rangle=1\) (\(\delta=\alpha_1+\alpha_2+\alpha_3\)): the chambers are triangles, and those of length \(\le 8\) are drawn.
```

**Ã₁**: all chambers are contained in the half-plane \(a+b>0\). On the affine line \(a+b=1\), the walls are the integer points and the chambers are the open unit intervals: \(C\leftrightarrow(0,1)\), \(sC\leftrightarrow(-1,0)\), \(tC\leftrightarrow(1,2)\), \(stC\leftrightarrow(-2,-1)\), and so on. Hence

\[
U=\{a+b>0\}\cup\{0\},\qquad U^\circ=\{a+b>0\}.
\]

## Role in the problem

- \(U^\circ\) is the place where “pairwise intersection” happens: \(P\cap Q\cap U^\circ\ne\varnothing\) ([[pairwise-intersection]]).
- The convexity of \(U^\circ\) is used repeatedly: in the averaging argument of Lemma 2.5, and in the zero arguments of Lemmas 2.10–2.12 ([[separation-lemmas]]).
- The \(W\)-stability of \(U^\circ\) gives Remark 2.9(2): an intersecting set remains an intersecting set under the action of \(W\); the repair construction relies on this when it moves walls with the reflections \(\sigma_n\).
- The gallery from \(xC\) to \(xyC\) is the starting point of §2.3 ([[chamber-path]]).

## Common pitfalls

- In general \(U^\circ\) cannot be taken to be \(U\setminus\{0\}\) (in Ã₁ the two happen to coincide, but this is not a general phenomenon). To decide whether a point of \(U\) lies in \(U^\circ\), look at whether its stabilizer is finite (Lemma 2.3).
- “Chambers are pairwise disjoint” refers to open chambers; closed chambers share faces.

## Sources

- Chen–Hu, arXiv:2503.06432v10, §2.1 (\(C\), chambers, the faces \(C_I\) and their stabilizers, \(U\), \(U^\circ\), Remark 2.1).
- Humphreys 1990, §5.13 (fundamental domain and Tits cone for the contragredient representation).
- Project report `definitions-and-theorems.md`, Definition 12.
