## Definition

Write \(a=s_m\cdots s_1\) (reduced) and, starting from the state \(y\), multiply on the left by \(s_1,s_2,\dots,s_m\) in turn. At the state \(w\), on meeting the letter \(s\), there are two choices:

- **crossing**: the state becomes \(sw\), contributing the factor \(1\);
- **fold**: allowed only when \(sw<w\); the state stays the same, contributing the factor \(\xi_s=v^{L(s)}-v^{-L(s)}\).

Such a sequence of choices is called a **path**; its **fold weight** is the sum of the \(L(s)\) over its folds; a path whose start and end coincide is called a **closed path**. By the [[hecke-multiplication-rule|multiplication rule]]

\[
T_sT_w=\begin{cases}T_{sw},& sw>w,\\ T_{sw}+\xi_sT_w,& sw<w,\end{cases}
\]

the coefficient \(f_{a,y,z}\) of \(T_z\) in \(T_aT_y\) is the sum of the fold monomials of all paths from \(y\) to \(z\). By [[degree-no-cancellation|no cancellation of leading terms]],

\[
\deg f_{a,y,z}=\max\{\text{fold weight of a path from }y\text{ to }z\}.
\]

## Intuition

This is the mirror image of Chen–Hu's [[deletion-expansion|deletion expansion]]: Chen–Hu fix \(x\) and **multiply on the right** along a reduced word of \(y\), and at a right descent of the current element a letter may be “deleted”; here we fix \(y\) and **multiply on the left** along a reduced word of \(a\), and at a left descent of the current state one may “fold”. Both sides use the same multiplication rule, only in opposite directions.

The name “fold” comes from the picture of galleries: a crossing walks through a wall, while a fold stops at the wall and turns back the way it came, so that the state is unchanged.

## Examples

**\(A_2\), \(L=\ell\), \(a=y=w_0=sts\).** The letters are, in order, \(s_1=s\), \(s_2=t\), \(s_3=s\). Starting from \(sts\):

- Step 1 (\(s\)): \(s\cdot sts=ts<sts\), so one can cross to \(ts\), or fold and stay at \(sts\).
- Step 2 (\(t\)): at \(ts\), \(t\cdot ts=s\) is shorter, so one can cross to \(s\) or fold; at \(sts\), \(t\cdot sts=st\) is shorter, so one can cross to \(st\) or fold.
- Step 3 (\(s\)): at \(s\) one can cross to \(e\) or fold; at \(ts\), \(s\cdot ts=sts\) is longer, so one can only cross to \(sts\); at \(st\) one can cross to \(t\) or fold; at \(sts\) one can cross to \(ts\) or fold.

There are two paths back to \(sts\): “fold, fold, fold” (fold weight 3) and “cross, fold, cross” (through \(ts\), fold weight 1). So \(f_{w_0,w_0,w_0}=\xi^3+\xi\), of degree 3.

```widget folds
group: A2
mode: tang
a: sts
y: sts
path: FFF
caption: Figure: Tang's picture, in which the state \(w\) is drawn as the chamber \(w^{-1}C\), so that multiplying on the left by a letter crosses a wall of the current chamber. It starts with the closed path “fold, fold, fold” (red dots mark the folds); after “Restart” you choose to cross or fold yourself, and “All paths” groups the paths by their end into the coefficients \(f_{w_0,w_0,z}\).
```

**\(\widetilde A_1\), \(L=\ell\), \(a=sts\), \(y=s\).** Step 1 (\(s\)): \(s\cdot s=e<s\), so cross to \(e\) or fold and stay at \(s\); step 2 (\(t\)): from both states one can only cross, to \(t\) or to \(ts\); step 3 (\(s\)): only crossing, to \(st\) or to \(sts\). So \(T_{sts}T_s=T_{st}+\xi T_{sts}\), and \(f_{sts,s,sts}=\xi\), of degree 1.

## Role in the problem

\(\deg f_{a,y,y}=D\) gives a closed path from \(y\) back to \(y\) of fold weight \(D\) ([[closed-coefficient]]). The middle part of the proof is entirely an analysis of this path: every state it passes through has the same cone ([[maximal-path-cone]]), each fold leaves behind a “fold root”, and the boundary roots of the cone are all such fold roots ([[boundary-fold-roots]]). Lean item: [sharp-paths](#/lean/item/sharp-paths).

## Common pitfalls

- Direction: here one multiplies on the left along \(a\), while Chen–Hu's deletion sequences multiply on the right along \(y\). The two are mirror images; do not mix their notation.
- A fold is allowed only at a **left** descent of the current state; what decides is the state at that moment, not the starting point.
- \(f_{a,y,z}\) does not depend on the choice of a reduced word of \(a\), but the set of paths does.

## Sources

- Tang 2026 §2 (paths, fold weight, closed paths).
- Deletion expansion: Chen–Hu v10 §1.2.
- Lean: `LusztigBound/Sharp/Paths.lean`.
