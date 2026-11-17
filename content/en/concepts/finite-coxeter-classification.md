## Statement

(Coxeter 1935) Let \((W,S)\) be a Coxeter system of finite rank. \(W\) is the direct product of the Coxeter groups corresponding to its irreducible components (the connected components of the Coxeter graph), and \(W\) is finite if and only if each component is finite. The irreducible finite Coxeter systems are exactly the types in the table below (a list without repetitions takes \(A_n\ (n\ge1)\), \(B_n\ (n\ge2)\), \(D_n\ (n\ge4)\), \(E_6,E_7,E_8\), \(F_4\), \(H_3\), \(H_4\), and \(I_2(m)\) with \(m=5\) or \(m\ge7\); \(I_2(3)=A_2\), \(I_2(4)=B_2\), \(I_2(6)=G_2\)).

**Criterion**: \(W\) is finite if and only if the bilinear form \(\operatorname{B}\) of the geometric representation is positive definite (Humphreys 1990 §6.4).

| Type | Coxeter graph | Order of the group | \(\ell(w_0)\) |
|---|---|---|---|
| \(A_n\ (n\ge1)\) | path with \(n\) vertices | \((n+1)!\) | \(n(n+1)/2\) |
| \(B_n\ (n\ge2)\) | path, with the edge at one end labeled 4 | \(2^n\,n!\) | \(n^2\) |
| \(D_n\ (n\ge4)\) | path, forking into two vertices at one end | \(2^{n-1}\,n!\) | \(n(n-1)\) |
| \(E_6,E_7,E_8\) | the three arms at the branch point have lengths 1, 2, \(n-4\) | 51840, 2903040, 696729600 | 36, 63, 120 |
| \(F_4\) | path with 4 vertices, with the middle edge labeled 4 | 1152 | 24 |
| \(H_3\) | path with 3 vertices, with the edge at one end labeled 5 | 120 | 15 |
| \(H_4\) | path with 4 vertices, with the edge at one end labeled 5 | 14400 | 60 |
| \(I_2(m)\ (m\ge3)\) | a single edge labeled \(m\) | \(2m\) | \(m\) |

The last column \(\ell(w_0)\) also equals the number of reflections and the number of positive roots.

## Intuition

Finiteness is equivalent to Euclidean geometry (\(\operatorname{B}\) positive definite). Positive definiteness is a very strong constraint: the graph can have no cycles and at most one branch point, and large labels can only occur in very short graphs. That is why the finite types consist of only these few families.

## Examples

- Rank 2: \(I_2(m)\) is finite for every finite \(m\), since \(\det\begin{pmatrix}1&-\cos(\pi/m)\\-\cos(\pi/m)&1\end{pmatrix}=\sin^2(\pi/m)>0\).
- Irreducible of rank 3: exactly \(A_3\) (labels 3, 3, 2, order 24), \(B_3\) (4, 3, 2, order 48) and \(H_3\) (5, 3, 2, order 120), corresponding to the triangle group condition \(\tfrac1p+\tfrac1q+\tfrac1r>1\).
- In Chen–Hu Example 5.3, the induced subgraph on \(\{s_2,s_3,s_4\}\) is the path \(s_3-s_2-s_4\), i.e. \(A_3\); the induced subgraph \(s_1\overset6-s_2-s_3\) on \(\{s_1,s_2,s_3\}\) is not in the table (it is the affine type \(\widetilde G_2\)).

## Role in the problem

- Computing \(N_L(W)\) requires deciding, for each \(I\subseteq S\), whether it is spherical, and finding \(\ell(w_I)\); this relies on the table. For example, the longest elements of the irreducible finite types of rank 3 have length at most 15 (\(H_3\)), so when the maximal finite label is \(M\ge17\), the finite parabolic subgroups of rank 3 of length \(\ge M\) can only be \(A_1\times I_2(M-1)\) or \(A_1\times I_2(M)\) (main project report `large-label-tail-maximizer-reduction.md`).
- [[finite-type-known]]: when \(W\) is finite, \(N_L(W)=L(w_0)\), and Lusztig 2003 Lemma 13.3 proves that it is a bound; Chen–Hu v10 §5.1 points out that in this case \(|\mathfrak P|=|\Phi^+|=N(W)\).
- [[coxeter-types]] further distinguishes the infinite groups by the signature of \(\operatorname{B}\).

## Sources

- Coxeter 1935 (the original classification).
- Humphreys 1990 Chapter 2 (classification, orders of the groups), §6.4 (finite if and only if positive definite).
- Lusztig 2003 §1.11, §1.20–1.21, Lemma 13.3.
- Chen–Hu v10 §5.1, §5.3.
