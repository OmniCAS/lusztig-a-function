## Content

Let \(V\) be a real vector space of dimension \(n\). A symmetric bilinear form \(\operatorname{B}:V\times V\to\mathbb R\) is linear in each variable and satisfies \(\operatorname{B}(u,v)=\operatorname{B}(v,u)\).

- The **Gram matrix** of vectors \(v_1,\dots,v_k\) is \(G=(\operatorname{B}(v_i,v_j))_{i,j}\); for a basis of \(V\), it is the matrix of \(\operatorname{B}\).
- \(\operatorname{B}\) is **positive definite** if \(v\ne0\Rightarrow\operatorname{B}(v,v)>0\), and **positive semidefinite** if \(\operatorname{B}(v,v)\ge0\). The **radical** is \(\operatorname{rad}\operatorname{B}=\{v:\operatorname{B}(v,\cdot)=0\}\); \(\operatorname{B}\) is nondegenerate if its radical is zero.
- **Sylvester's law of inertia**: there is a basis in which the matrix of \(\operatorname{B}\) is diagonal, with \(p\) diagonal entries \(+1\), \(q\) entries \(-1\) and the rest 0; \((p,q)\) is called the signature and does not depend on the choice of basis.
- **Rank inequality**: \(\operatorname{rank}G\le\dim\operatorname{span}\{v_1,\dots,v_k\}\le n\). Reason: if \(A\) is the \(n\times k\) matrix whose columns are the coordinates of the \(v_i\), and \(G_0\) is the matrix of \(\operatorname{B}\), then \(G=A^{\mathsf T}G_0A\).

## Intuition

\(\operatorname{B}\) is a “generalized inner product” that may have negative or null directions. The three main classes of Coxeter groups correspond roughly to three geometries: positive definite is Euclidean geometry (finite type), positive semidefinite and degenerate is affine geometry (affine type), and signature \((n-1,1)\) is Lorentzian/hyperbolic geometry.

## Examples

- The Gram matrix of the geometric representation in rank 2 is \(\begin{pmatrix}1&-\cos(\pi/m)\\-\cos(\pi/m)&1\end{pmatrix}\), with determinant \(\sin^2(\pi/m)>0\), so it is positive definite for \(m<\infty\). For \(m=\infty\) it is \(\begin{pmatrix}1&-1\\-1&1\end{pmatrix}\), positive semidefinite of rank 1, with radical spanned by \(\alpha_s+\alpha_t\).
- The \(k\times k\) matrix with diagonal entries 1 and all off-diagonal entries equal to \(a\), \(G=(1-a)I+aJ\), has eigenvalues \(1-a\) (with multiplicity \(k-1\)) and \(1+(k-1)a\) (with multiplicity 1). So as long as \(a\ne1\), \(\operatorname{rank}G\ge k-1\).

## Role in the problem

- The [[geometric-representation]] is defined by \(\operatorname{B}(\alpha_s,\alpha_t)=-\cos(\pi/m_{st})\) (\(-1\) when \(m_{st}=\infty\)), and \(W\) preserves \(\operatorname{B}\). [[finite-coxeter-classification]]: \(W\) is finite if and only if \(\operatorname{B}\) is positive definite; [[coxeter-types]] classifies by the signature.
- The condition \(|\operatorname{B}(\alpha,\beta)|<1\) in [[dihedral-criterion]] and [[finite-cosine-set]].
- [[ramsey-gram]]: Ramsey's theorem yields \(r+2\) roots whose pairwise inner products all equal \(a\) (\(r=|S|=\dim V\)); the second example above shows that their Gram matrix has rank at least \(r+1\), which exceeds \(\dim V\), a contradiction (Chen–Hu v10 §4).

## Sources

- Standard linear algebra textbooks (Sylvester's law of inertia, Gram matrices).
- Chen–Hu v10 §2.1 (definition of \(\operatorname{B}\)), §4 (rank of the Gram matrix).
- Humphreys 1990 §5.3, §6.4.
