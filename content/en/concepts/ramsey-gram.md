## Content

This is the argument by which Chen–Hu v10 §4 proves Theorem 1.5. Let \(\mathfrak{Q}\) be an [[intersecting-set|intersecting set]] and \(r:=\dim V=|S|\).

1. **Colours.** Let
   \[
   \mathcal{C}ol:=\{c\in\mathbb{R}:\ |c|<1,\ c=B(\alpha,\beta)\ \text{for some}\ \alpha,\beta\in\Phi^+\}.
   \]
   By Lemma 2.6 ([[finite-cosine-set]]), \(\mathcal{C}ol\) is a finite set in finite rank; write it as \(\{c_1,\dots,c_m\}\).
2. **Colouring.** Regard \(\mathfrak{Q}\) as the vertex set of a complete graph. For distinct \(P,Q\in\mathfrak{Q}\), Lemma 2.5 gives \(|B(\alpha_P,\alpha_Q)|<1\), so \(B(\alpha_P,\alpha_Q)\in\mathcal{C}ol\). Colouring the edge \(PQ\) with this colour gives an \(m\)-colouring.
3. **Ramsey.** If \(|\mathfrak{Q}|\ge R(r+2;m)\), then by Theorem 4.1 ([[ramsey-theorem]]) there exist \(a\in\mathcal{C}ol\) and \(\mathfrak{Q}'\subseteq\mathfrak{Q}\) with \(|\mathfrak{Q}'|=r+2\) such that the roots of any two distinct walls of \(\mathfrak{Q}'\) have inner product \(a\).
4. **Gram matrix.** Write \(q:=|\mathfrak{Q}'|=r+2\) and let \(J\) be the \(q\times q\) all-ones matrix. Then
   \[
   G:=\bigl(B(\alpha_P,\alpha_Q)\bigr)_{P,Q\in\mathfrak{Q}'}=(1-a)I+aJ .
   \]
5. **Rank contradiction.** \(\operatorname{rank}\{\alpha_P:P\in\mathfrak{Q}'\}\ge\operatorname{rank}G\ge q-1=r+1>r=\dim V\), which is impossible.

Conclusion: \(|\mathfrak{Q}|<R(r+2;m)\), where \(r=|S|\) and \(m=|\mathcal{C}ol|\) depend only on \((W,S)\).

### Eigenvalues and rank

The eigenvalues of \(J\) are \(q\) (with the all-ones vector \(\mathbf{1}\) as eigenvector) and \(0\) (with multiplicity \(q-1\) and eigenspace \(\mathbf{1}^\perp\)). Hence

\[
G=(1-a)I+aJ:\qquad
\lambda_1=1+(q-1)a\ \ (\text{multiplicity }1),\qquad
\lambda_2=1-a\ \ (\text{multiplicity }q-1).
\]

Since \(|a|<1\), \(1-a>0\), so \(\operatorname{rank}G\ge q-1\). Moreover \(\operatorname{rank}G=q-1\) exactly when \(1+(q-1)a=0\), i.e. \(a=-\tfrac{1}{q-1}\); otherwise \(\operatorname{rank}G=q\). This is precisely the dichotomy stated in the paper.

### Why \(\operatorname{rank}\{\alpha_P\}\ge\operatorname{rank}G\)

In the basis \(\Delta=\{\alpha_s\}\), let \(X\) be the \(r\times q\) matrix whose columns are the coordinates of the \(\alpha_P\), and \(M=(B(\alpha_s,\alpha_t))_{s,t}\). Then \(G=X^{\mathsf T}MX\), so \(\operatorname{rank}G\le\operatorname{rank}X=\operatorname{rank}\{\alpha_P\}\). \(B\) can be degenerate (affine type) or even indefinite (hyperbolic type), so \(\operatorname{rank}G\) may be smaller than the rank of the family of vectors, but the inequality always goes in the right direction.

## Intuition

Each of the three steps does one thing:

- **finitely many colours** compresses the infinitely many possible “angles” into finitely many;
- **Ramsey** “purifies” a large set into a subset in which all pairwise inner products are equal;
- **linear algebra** shows that in an \(r\)-dimensional space there can be at most \(r+1\) roots whose pairwise inner products all equal \(a\neq1\), because their Gram matrix has rank at least their number minus one.

**Why there are finitely many colours.** The paper cites Björner–Brenti 2005 Proposition 4.5.5 directly. Intuitively: when \(|B(\alpha,\beta)|<1\), the two reflections generate a finite dihedral group, and \(\alpha,\beta\) are two roots of a root system of type \(I_2(m')\), so \(B(\alpha,\beta)=\cos(j\pi/m')\). Finite subgroups are conjugate to subgroups of finite standard parabolic subgroups (BB05 Theorem 4.5.3, cited in §5.3 of the paper), so \(m'\) can take only finitely many values.

**Why \(r+2\) rather than \(r+1\).** If \(a=-1/(q-1)\), the rank of the Gram matrix drops by one. With \(q=r+2\), even after the drop one still has \(q-1=r+1>r\).

## Examples

**The degenerate case: the three simple roots of \(\widetilde A_2\).** All pairwise inner products are \(-1/2\), \(q=3\), \(a=-1/2=-1/(q-1)\). The eigenvalues of \(G\) are \(0,\tfrac32,\tfrac32\), so \(\operatorname{rank}G=2\); but \(\alpha_r,\alpha_s,\alpha_t\) are linearly independent, of rank 3. So \(\operatorname{rank}G\) can be strictly smaller than the rank of the family of vectors. These three walls are the three sides of the fundamental alcove and form an intersecting set.

**Number of colours and the bound: \(\widetilde A_2\).** The positive roots all have the form \(\beta+k\delta\) (\(\beta\) a root of the finite \(A_2\)), and \(B(\beta+k\delta,\beta'+k'\delta)=B(\beta,\beta')\in\{\pm1,\pm\tfrac12\}\). So \(\mathcal{C}ol=\{-\tfrac12,\tfrac12\}\), \(m=2\), \(r=3\). The paper's bound gives \(|\mathfrak{Q}|<R(5;2)\), which is the classical two-colour Ramsey number \(R(5,5)\), whose exact value is still unknown. Yet a maximal intersecting set of \(\widetilde A_2\) has only 3 walls (§5.2).

## Role in the problem

This is the entire proof of [[chen-hu-thm-1-5]]. Together with [[chen-hu-thm-1-4]] it gives \(N'(W)<\infty\) and the main theorem. The argument uses only the two facts “finitely many colours” and “finite dimension”, which is why the bound is extremely crude.

## Common pitfalls

- **Finitely many colours relies on finite rank** (Lemma 2.6). In infinite rank there can be infinitely many colours, and the argument breaks down.
- **Only the fact “the inner products of distinct walls lie in \((-1,1)\)” is used.** The argument uses none of the additional structure of the construction in Theorem 1.4 (such as \(\mathbf{S}\), \(\mathbf{U}\)), and it does not distinguish whether an intersecting set can be realized by a deletion sequence.
- **The Ramsey bound is just an explicit way of writing existence.** \(R(r+2;m)\) grows extremely fast and cannot be used as a practical degree bound.

## Sources

- Chen–Hu v10 §4: Theorem 4.1 and the proof that follows it; Lemma 2.5, Lemma 2.6.
- Graham–Rothschild–Spencer, *Ramsey Theory*, §1.1 (cited in the paper).
- Björner–Brenti 2005 Proposition 4.5.5 (the source of Lemma 2.6), Theorem 4.5.3.
- Project reports definitions-and-theorems.md §9, proof-strategy.md §7.
