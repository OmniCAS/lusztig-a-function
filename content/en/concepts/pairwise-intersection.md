## Definition

Notation as in [[geometric-representation]] and [[root-hyperplanes]]: \(V\) is the space of the geometric representation, \(V^*\) its dual, \(\mathfrak{P}=\{H_\alpha:\alpha\in\Phi^+\}\) the set of all positive root hyperplanes (“walls”), \(\alpha_P\in\Phi^+\) the positive root corresponding to the wall \(P\), and \(U^\circ\) the interior of the Tits cone \(U\) ([[chambers-tits-cone]]).

Chen–Hu v10 §2.2 defines, for arbitrary subsets \(A,B\) of \(V^*\),

\[
A\mathbin{\overset{\circ}{\cap}}B:=A\cap B\cap U^\circ .
\]

(The summaries on this site write this symbol as ⋒.)

**Definition 2.7.**

1. Let \(\mathfrak{P}_1,\mathfrak{P}_2\subseteq\mathfrak{P}\). If \(H_1\mathbin{\overset{\circ}{\cap}}H_2\neq\varnothing\) for all \(H_1\in\mathfrak{P}_1\) and \(H_2\in\mathfrak{P}_2\), then \(\mathfrak{P}_1\) and \(\mathfrak{P}_2\) are said to **intersect pairwise**.
2. If \(\mathfrak{P}_1=\{P\}\) consists of a single wall, one also says that \(P\) intersects pairwise with \(\mathfrak{P}_2\).

Convention: \(\varnothing\) intersects pairwise with every subset of \(\mathfrak{P}\).

For two **distinct** walls, the [[dihedral-criterion]] (Lemma 2.5) translates the condition into a numerical one:

\[
P\neq Q:\qquad P\mathbin{\overset{\circ}{\cap}}Q\neq\varnothing
\iff |B(\alpha_P,\alpha_Q)|<1
\iff \langle\sigma_P,\sigma_Q\rangle\ \text{is a finite dihedral group}.
\]

For one and the same wall, \(P\mathbin{\overset{\circ}{\cap}}P=P\cap U^\circ\) is always nonempty (Corollary 2.4).

## Intuition

All the \(H_\alpha\) are linear hyperplanes through the origin, so \(P\cap Q\) contains at least the origin. Saying “intersect” without any restriction carries no information; the real information is whether the intersection reaches into \(U^\circ\).

The points of \(U^\circ\) are exactly the points with finite stabilizer ([[finite-stabilizer]], Lemma 2.3). So \(P\mathbin{\overset{\circ}{\cap}}Q\neq\varnothing\) says that \(\sigma_P\) and \(\sigma_Q\) have a common fixed point with finite stabilizer, that is, that the two reflections generate a finite dihedral group. Geometrically, one can think of it as: the intersection of the two walls is “visible” inside the Tits cone.

Two extremes: when \(W\) is finite, \(U=V^*\), the origin lies in \(U^\circ\), and any two walls intersect. When \(W\) is of affine type, on the slice \(\langle f,\delta\rangle=1\) the walls become affine hyperplanes, and two walls intersect if and only if they are not parallel (§5.2 of the paper).

## Examples

**Finite dihedral \(I_2(m)\).** \(V^*\) is a plane and \(U^\circ=V^*\). The \(m\) walls all pass through the origin and intersect pairwise.

**Infinite dihedral (\(m_{st}=\infty\)).** \(B(\alpha_s,\alpha_t)=-1\), and the positive roots are \((n+1)\alpha_s+n\alpha_t\) and \(n\alpha_s+(n+1)\alpha_t\) (\(n\ge0\)). In the coordinates \((a,b)=(\langle f,\alpha_s\rangle,\langle f,\alpha_t\rangle)\), a standard fact gives \(U^\circ=\{a+b>0\}\). Every wall is a line through the origin, two distinct lines meet only at the origin, and the origin is not in \(U^\circ\). So no two distinct walls intersect. This agrees with the inner-product criterion, e.g. \(B(\alpha_s,2\alpha_s+\alpha_t)=2-1=1\).

**Affine \(\widetilde A_2\).** Write \(\delta=\alpha_r+\alpha_s+\alpha_t\); it lies in the radical of \(B\) (\(B(\delta,\cdot)=0\)). Every positive root has the form \(\beta+k\delta\), where \(\beta\) is a root of the finite \(A_2\). On the slice \(\langle f,\delta\rangle=1\), the wall \(H_{\beta+k\delta}\) is the line \(\langle f,\beta\rangle=-k\). Since \(B(\beta+k\delta,\beta'+k'\delta)=B(\beta,\beta')\), two walls intersect if and only if \(\beta\neq\pm\beta'\), that is, if and only if the two lines are not parallel.

## Role in the problem

- The definition of an [[intersecting-set]] is exactly “intersects pairwise with itself”.
- In the [[repair-construction]], the propagation layer \(\mathfrak{A}_{i+1}\) is defined by “\(P\) does not intersect pairwise with \(\sigma_n(\mathfrak{A}_i)\)”. The convention for the empty set (together with the finiteness of \(\mathfrak{Q}_{n-1}\)) guarantees that the propagation stops after finitely many steps.
- The lemmas proving the invariant \(\mathbf{I}(n)\) are all stated in this language: Lemma 3.4 (\(H_n\) intersects pairwise with \(\mathfrak{Q}_{n-1}\)), Lemma 3.9 (\(\sigma_n(\mathfrak{A})\) and \(\mathfrak{B}\) intersect pairwise), Lemma 3.10.
- Via Lemma 2.5, pairwise intersection becomes the inner-product condition \(|B|<1\), which is the starting point for colouring the edges in the [[ramsey-gram]] argument.

## Common pitfalls

- This is not “intersecting in \(V^*\)”: in \(V^*\) any two walls meet at the origin.
- “\(\mathfrak{P}_1\) and \(\mathfrak{P}_2\) intersect pairwise” constrains only the pairs of walls across the two sets; it does not require the walls inside \(\mathfrak{P}_1\) to intersect pairwise.
- Pairwise intersection does not mean that the whole family of walls has a common point; see [[intersecting-set]].

## Sources

- Chen–Hu v10 §2.2: the notation \(\overset{\circ}{\cap}\), Definition 2.7, the convention for the empty set.
- Chen–Hu v10 Lemma 2.3, Corollary 2.4, Lemma 2.5; the paper notes that Lemma 2.5 is essentially Björner–Brenti 2005 Proposition 4.5.4.
- Chen–Hu v10 §5.2: in the affine case, “intersect if and only if the directions differ”.
