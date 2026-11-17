## Content

Let \(V^*\) be a finite-dimensional real vector space (in Chen–Hu, the dual of the space \(V\) of the geometric representation).

- **Linear hyperplane**: the zero set of a nonzero linear function. For \(\alpha\in V\), Chen–Hu write \(H_\alpha=\{f\in V^*:\langle f,\alpha\rangle=0\}\).
- It divides \(V^*\setminus H_\alpha\) into two **open half-spaces** \(\{\langle f,\alpha\rangle>0\}\) and \(\{\langle f,\alpha\rangle<0\}\). If \(\langle f,\alpha\rangle\langle g,\alpha\rangle<0\), \(H_\alpha\) is said to **separate** \(f\) and \(g\); for \(A,B\subset V^*\setminus H_\alpha\), if \(A\) lies entirely on one side and \(B\) entirely on the other, \(H_\alpha\) is said to separate \(A\) and \(B\).
- **Convex set**: for all \(f,g\in A\), the segment \([f,g]=\{\lambda f+(1-\lambda)g:0\le\lambda\le1\}\subseteq A\). **Convex cone**: nonempty, and \(f,g\in A,\ \lambda,\mu>0\Rightarrow\lambda f+\mu g\in A\).
- An intersection of convex sets is again a convex set, and a nonempty intersection of convex cones is again a convex cone; open half-spaces are convex cones; the interior and the closure of a convex set are again convex.
- **Zero lemma** (Chen–Hu Lemma 2.10): if \(A\) is convex, \(f_1,f_2\in A\) and \(\langle f_1,\alpha\rangle\langle f_2,\alpha\rangle\le0\), then \(H_\alpha\cap A\ne\varnothing\). Proof: apply the intermediate value theorem on the segment \([f_1,f_2]\subseteq A\).

## Intuition

A hyperplane cuts the space into two sides; convexity guarantees that if two points of the same convex set lie on opposite sides of a wall, the segment joining them crosses the wall inside this set. The geometric arguments of Chen–Hu are almost entirely about “which wall separates which points”.

## Examples

In \(\mathbb R^2\), the first quadrant \(\{x>0,y>0\}\) is the intersection of two open half-spaces, and is a convex cone. The line \(x=y\) (take \(\alpha=(1,-1)\)) separates \((1,2)\) and \((2,1)\); the segment joining them crosses it at \((1.5,1.5)\), and the crossing point is still in the quadrant. A non-example: \(\{x>0,y>0\}\cup\{x<0,y<0\}\) is closed under positive scalar multiples, but the segment from \((1,1)\) to \((-1,-1)\) passes through the origin, which is not in the set, so the set is not convex.

## Role in the problem

- [[root-hyperplanes]]: \(\mathfrak P=\{H_\alpha:\alpha\in\Phi^+\}\).
- [[chambers-tits-cone]]: the fundamental chamber \(C=\bigcap_s\{\langle f,\alpha_s\rangle>0\}\) is an open simplicial cone; the Tits cone \(U=\bigcup_w w\overline C\) is a union of many cones, but it and its interior \(U^\circ\) are still convex cones — a nontrivial classical fact (cited in Chen–Hu v10 §2.1).
- The proof of the [[dihedral-criterion]] averages the orbit of \(f\in C\) under the finite group \(W'\); the average point is still in \(U^\circ\), and this uses exactly convexity.
- The [[separation-lemmas]] (Lemmas 2.10–2.12) all follow from the zero lemma; [[chamber-distance]] measures distance by the number of separating hyperplanes.

## Sources

- Standard textbooks on convex geometry.
- Chen–Hu v10 §2.1 (definition of “separate” and convexity of the Tits cone), proof of Lemma 2.5, Lemma 2.10.
