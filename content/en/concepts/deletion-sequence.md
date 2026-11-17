## Definition

Fix \(x,y\in W\) and a reduced expression \(y=s_1s_2\cdots s_k\) (\(s_i\in S\)). For a sequence of indices \(I:\ 1\le i_1<\cdots<i_p\le k\), Chen–Hu v10 §1.2 writes

\[
z_I:=x\,s_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_p}}\cdots s_k,\qquad
\xi_I:=\prod_{n=1}^{p}\bigl(v^{L(s_{i_n})}-v^{-L(s_{i_n})}\bigr),
\]

where \(\widehat{\ \cdot\ }\) means that the letter is omitted. \(I\) is called an **admissible deletion sequence** if for every \(n=1,\dots,p\) (equation (1.3) of v10)

\[
x s_1 s_2\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_{n-1}}}\cdots s_{i_n-1}\,s_{i_n}
\;<\;
x s_1 s_2\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_{n-1}}}\cdots s_{i_n-1}.
\]

Here \(<\) is the Bruhat order, and the letters omitted on both sides are \(s_{i_1},\dots,s_{i_{n-1}}\). Denote the right-hand side by \(x'_n\): it is the current element “after the first \(n-1\) deleted letters have been removed, just before the \(i_n\)-th letter is read”. The condition is \(x'_ns_{i_n}<x'_n\). The two sides differ only by right multiplication by a generator, so this is equivalent to \(\ell(x'_ns_{i_n})<\ell(x'_n)\), i.e. \(s_{i_n}\) is a right descent of \(x'_n\) ([[descent-set]]).

Induction on \(k\) ([[deletion-expansion]]) gives equation (1.2) of v10:

\[
T_xT_y=\sum_{I\ \text{admissible}}\xi_I\,T_{z_I},
\qquad\text{hence}\qquad
f_{x,y,z}=\sum_{I\ \text{admissible},\ z_I=z}\xi_I .
\]

### The number of deletions \(p\) and the degree

Write \(L_m:=\max_{s\in S}L(s)\). Since every \(L(s)>0\),

\[
\deg\xi_I=\sum_{n=1}^{p}L(s_{i_n})\le pL_m,\qquad v^{-pL_m}\xi_I\in\mathbb{Z}[v^{-1}].
\]

Moreover, \(\xi_I=v^{\sum_n L(s_{i_n})}\prod_n\bigl(1-v^{-2L(s_{i_n})}\bigr)\) has leading coefficient \(+1\), so the leading terms of the various terms for the same \(z\) do not cancel. From (1.2) one obtains directly (the paper needs only the inequality):

\[
\deg f_{x,y,z}=\max\Bigl\{\sum_{n=1}^{p}L(s_{i_n})\ :\ I\ \text{admissible},\ z_I=z\Bigr\}
\le L_m\cdot\max\{p: I\ \text{admissible},\ z_I=z\}.
\]

Therefore, to prove that the degrees of the structure constants are uniformly bounded, it suffices to prove that the length \(p\) is uniformly bounded over all \(x,y\) and all admissible \(I\). [[chen-hu-thm-1-4]] says that every admissible \(I\) gives an intersecting set of size \(p\), so \(p\le N'(W)\); [[chen-hu-thm-1-5]] says that \(N'(W)<\infty\). Together:

\[
\deg f_{x,y,z}\le N'(W)\cdot\max_{s\in S}L(s)=N'_L(W)\qquad\text{for all } x,y,z\in W.
\]

## Intuition

Start from \(T_x\) and multiply on the right by \(T_{s_1},\dots,T_{s_k}\) in turn. When \(s_j\) is read, if the current element \(w\) satisfies \(ws_j>w\), the only move is to \(ws_j\); if \(ws_j<w\), the [[hecke-multiplication-rule]] gives two terms: move to \(ws_j\), or “delete” \(s_j\), staying at \(w\) and multiplying by the factor \(v^{L(s_j)}-v^{-L(s_j)}\). Condition (1.3) says precisely that every deletion takes place at a descent.

So the degree of \(f_{x,y,z}\) depends only on “how many deletions are possible at most, and which letters are deleted”.

## Examples

Take \(A_2\), \(x=y=w_0=sts\), with the reduced expression \(s_1s_2s_3=s\cdot t\cdot s\) of \(y\). In \(A_2\), \(s,t\) are conjugate, so \(L(s)=L(t)\); write \(\xi=v^{L(s)}-v^{-L(s)}\). Expanding step by step, all the admissible deletion sequences are:

- \(I=\varnothing\): \(z_I=e\), coefficient \(1\);
- \(I=\{3\}\): \(z_I=s\), coefficient \(\xi\);
- \(I=\{2\}\): \(z_I=sts\), coefficient \(\xi\);
- \(I=\{1\}\): \(z_I=t\), coefficient \(\xi\);
- \(I=\{1,3\}\): \(z_I=ts\), coefficient \(\xi^2\);
- \(I=\{1,2\}\): \(z_I=st\), coefficient \(\xi^2\);
- \(I=\{1,2,3\}\): \(z_I=sts\), coefficient \(\xi^3\).

Take \(I=\{2\}\) for instance: \(x'_1=xs_1=st\), and \(x'_1s_2=s<st\), so (1.3) holds. \(I=\{2,3\}\) is not admissible: after deleting \(s_2\) the current element is still \(st\), and \(st\cdot s=sts>st\).

Hence

\[
T_{w_0}T_{w_0}=T_e+\xi(T_s+T_t+T_{w_0})+\xi^2(T_{st}+T_{ts})+\xi^3T_{w_0},
\]

\(f_{w_0,w_0,w_0}=\xi+\xi^3\), of degree \(3L(s)=L(w_0)=N_L(A_2)\). At \(v=1\) (\(\xi=0\)) only \(T_e\) remains, in agreement with \(w_0^2=e\).

## Role in the problem

This is the entry point of the Chen–Hu proof: it reduces “the degree of the structure constants” to “the number \(p\) of deletions”.

- [[chamber-path]] translates (1.3) into relative positions of walls and chambers;
- [[chen-hu-thm-1-4]] turns \(p\) deletions into an intersecting set of \(p\) walls;
- [[appendix-a-bruhat-paths]] rewrites (1.3) as an increasing path in the Bruhat order;
- LeanProver's [[example-5-3-certificate]] uses a finite-state machine to control the number of deletions directly.

## Common pitfalls

- \(p\) is the number of deletions, not \(\ell(y)\). \(\deg\xi_I\) is the sum of the weights of the deleted letters, and \(pL_m\) is only an upper bound for it; for equal parameters \(\deg\xi_I=p\).
- The descent condition must be checked on the current element \(x'_n\) after the deletions, not on \(x s_1\cdots s_{i_n-1}\) with no letter deleted. The latter is the \(x_n\) of [[chamber-path]].
- Uniform boundedness requires a bound on \(p\) that does not depend on \(x,y\). The trivial bound \(p\le\ell(y)\) is not enough ([[naive-degree-bound]]).

## Sources

- Chen–Hu v10 §1.2: equation (1.2) (the expansion), equation (1.3) (the descent condition), \(L_m\), \(v^{-pL_m}\xi_I\in\mathbb{Z}[v^{-1}]\), \(N'_L(W)=N'(W)L_m\).
- Project report proof-strategy.md §1, §8.
