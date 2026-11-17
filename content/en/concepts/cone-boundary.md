## Definition

Tang's **continuation cone** \(C(w)=\{c\in W\mid\ell(wc)=\ell(w)+\ell(c)\}\) is the [[cone-types|cone type]] \(\mathcal T(w)\): the elements that can be appended to \(w\) on the right without shortening it. The notation is that of the [[inversion-set]] page of this site: \(N(w)=\{\beta\in\Phi^+\mid w\beta<0\}\), and we write \(\mathrm{Inv}(c)=N(c^{-1})\). The length formula

\[
\ell(wc)+2\,|N(w)\cap\mathrm{Inv}(c)|=\ell(w)+\ell(c)
\]

shows that \(c\in C(w)\) if and only if \(N(w)\cap\mathrm{Inv}(c)=\varnothing\).

Let \(C\) be a continuation cone. Its **boundary** \(\partial C\) consists of the positive roots \(\gamma=d\alpha_s\) with \(d\in C\) and the neighbour \(ds\notin C\). (\(C\) is closed under prefixes, so necessarily \(ds>d\), and \(\gamma\) is automatically a positive root.)

**Tang 2026 Lemma 3.1.** Let \(C\) be a continuation cone and \(\gamma\in\partial C\).

1. There is a **witness** \(c_\gamma\) such that \(N(w)\cap\mathrm{Inv}(c_\gamma)=\{\gamma\}\) for every \(w\) with \(C(w)=C\). In particular \(\partial C\subseteq N(w)\).
2. For every \(w\) with \(C(w)=C\), \(\ell(wr_\gamma)=\ell(w)-1\).
3. \(C=\{c\mid c^{-1}\gamma>0\ \text{for all}\ \gamma\in\partial C\}\).

## Intuition

Think of the elements of \(W\) as [[chambers-tits-cone|chambers]], and of \(C\) as a region made of chambers. A positive root \(\gamma\) corresponds to a wall \(H_\gamma\). That \(\gamma=d\alpha_s\in\partial C\) means: the chamber \(d\) in \(C\) and the chamber \(ds\) outside \(C\) are adjacent across the wall \(H_\gamma\), so this wall is one of the “enclosing walls” of \(C\). Item 3 says that \(C\) is exactly the region enclosed by these walls: **to prove \(c\in C\), it suffices to check that \(c^{-1}\gamma>0\) for every boundary root \(\gamma\)**, that is, that no enclosing wall separates the chamber \(c\) from \(e\). Item 1 says that each enclosing wall can be crossed on its own: of all the enclosing walls, the witness \(c_\gamma\) crosses only \(\gamma\).

## Examples

**\(A_2\)**, \(S=\{s,t\}\), simple roots \(\alpha_s,\alpha_t\), and the third positive root \(\alpha_s+\alpha_t\).

| \(w\) | \(C(w)\) | \(\partial C(w)\) | \(N(w)\) |
|---|---|---|---|
| \(e\) | \(W\) | empty | empty |
| \(s\) | \(\{e,t,ts\}\) | \(\{\alpha_s\}\) | \(\{\alpha_s\}\) |
| \(st\) | \(\{e,s\}\) | \(\{\alpha_t,\ \alpha_s+\alpha_t\}\) | \(\{\alpha_t,\ \alpha_s+\alpha_t\}\) |
| \(sts\) | \(\{e\}\) | \(\{\alpha_s,\alpha_t\}\) | all three positive roots |

Take \(C(st)=\{e,s\}\) as an example: the chamber \(e\) lies against the wall \(\alpha_t\) (because \(t\notin C\)), and the chamber \(s\) lies against the wall \(s\alpha_t=\alpha_s+\alpha_t\) (because \(st\notin C\)). As witnesses one can take \(c_{\alpha_t}=t\) and \(c_{\alpha_s+\alpha_t}=st\): \(\mathrm{Inv}(t)=\{\alpha_t\}\) and \(\mathrm{Inv}(st)=N(ts)=\{\alpha_s,\ \alpha_s+\alpha_t\}\), and each meets \(N(st)\) in a single root. Item 3: \(c=s\) satisfies \(s\alpha_t=\alpha_s+\alpha_t>0\) and \(s(\alpha_s+\alpha_t)=\alpha_t>0\), so \(s\in C\); \(c=t\) has \(t^{-1}\alpha_t=-\alpha_t<0\), so \(t\notin C\).

```widget cone
group: A2
w: st
fallback: figures/a2-cone-boundaries.svg
alt: The cones C(s) and C(st) of A₂ and their boundaries
caption: Figure: the six chambers and three walls of \(A_2\); \(w=st\) is drawn as the chamber \(w^{-1}C=tsC\). The shaded region is the cone \(C(st)=\{e,s\}\); its boundary consists of the wall \(\alpha_t\) (simple, blue) and the wall \(\alpha_s+\alpha_t\) (not simple, orange), and the thick edges are the panels lying against them: the wall \(\alpha_s+\alpha_t\) lies against the chamber \(s\) only, not against \(e\). Click a chamber to change \(w\) and see the four cones of the table; the cones of \(\widetilde A_2\) are infinite.
```

Note that the boundary of \(C(st)\) contains the non-simple root \(\alpha_s+\alpha_t\): for a general cone, the boundary roots need not be simple. The heart of the proof of the sharp bound is precisely that, for the shortest \(y\), the boundary roots are all simple ([[boundary-simple-roots]]).

**\(\widetilde A_1\)**: a \(w\) ending in \(s\) has \(C(w)=\{e,t,ts,tst,\dots\}\) (the elements that do not begin with \(s\)), and its boundary is just \(\{\alpha_s\}\).

## Role in the problem

Each of the three items of Lemma 3.1 has its use in the proof of the sharp bound:

- item 1 gives \(\partial C\subseteq N(w)\); it is the basis of Step 1 (“\(W_I\) is finite”) of [[boundary-simple-roots|the short argument]], and also a tool in [[boundary-fold-roots|Lemma 4.3]];
- item 2 gives, in [[boundary-fold-roots|Lemma 4.4]], the shorter element \(yr_\gamma\), contradicting the minimality of \(y\);
- item 3 is used in Step 3 of the short argument and in [[tang-prop-5-5|Proposition 5.5]] to decide whether an element lies in the cone.

Lean item: [sharp-cone](#/lean/item/sharp-cone).

## Common pitfalls

- The boundary roots are not the inversion set: \(\partial C\subseteq N(w)\), and in general it is smaller. For example, the boundary of \(C(sts)=\{e\}\) consists of just the two simple roots, while \(N(sts)\) has three positive roots.
- The boundary is determined by the cone \(C\) and does not depend on the choice of a representative \(w\); a cone can have many representatives.

## Sources

- Tang 2026 §3, Lemma 3.1.
- General theory of cone types: Parkinson–Yau 2022 §1.7, Proposition 1.14.
- Lean: `LusztigBound/Sharp/Cone.lean`.
