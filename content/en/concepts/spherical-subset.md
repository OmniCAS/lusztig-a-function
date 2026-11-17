## Definition

A subset \(I\subseteq S\) is called spherical if the standard parabolic subgroup \(W_I\) is finite. \(\varnothing\) and singletons are always spherical. Chen–Hu speak of a “finite standard parabolic subgroup”.

**Theorem** (Lusztig 2003 Lemma 9.8, §11.1–11.2). Let \(I\) be spherical. Then \(W_I\) has a unique element of maximal length, written \(w_I\) (Lusztig writes \(w_0^I\)). It satisfies:

1. **Uniqueness and characterization**: \(w_I\) is the unique element of \(W_I\) such that “every element of \(I\) is a right descent”, and also the unique one such that “every element of \(I\) is a left descent”. More generally, if some \(w\in W_J\) satisfies \(J\subseteq D_R(w)\), then \(W_J\) is finite and \(w=w_J\) (proof of Lusztig 2003 Lemma 9.8).
2. **Descent sets in \(W\)**: \(D_L(w_I)=D_R(w_I)=I\). For \(s\notin I\), if \(\ell(w_Is)<\ell(w_I)\), then by the [[exchange-condition]] \(w_Is\) equals \(w_I\) with one letter deleted, so it lies in \(W_I\); hence \(s\in W_I\), contradicting \(s\notin I\).
3. **Complementary lengths**: for \(v\in W_I\),
\[
\ell(vw_I)=\ell(w_Iv)=\ell(w_I)-\ell(v).
\]
So every \(v\in W_I\) is both a prefix and a suffix of \(w_I\), and \(v\le w_I\) in the Bruhat order.
4. **Involution**: \(w_I^{-1}=w_I\) (by equality of lengths and uniqueness). Conjugation \(v\mapsto w_Ivw_I\) maps \(I\) to \(I\); it is a graph automorphism of \(W_I\) and preserves the weight function \(L\) (Lusztig 2003 §11.2).
5. **Counting**: \(\ell(w_I)\) equals the number of reflections in \(W_I\), and also the number of positive roots of \(W_I\); \(N(w_I)\) is exactly the set of all positive roots of \(W_I\).
6. **Weight**: \(L(w_I)=\sum_jL(s_j)\), summed over any reduced word of \(w_I\).

**In the language of cosets**: for \(x\in W^I\), \(xw_I\) is the longest element of the coset \(xW_I\); the cone type of \(w_I\) is \({}^IW\) ([[coset-representatives]]). The candidate optimal bound is \(N_L(W)=\max\{L(w_I):I\text{ spherical}\}\).

Criterion: \(I\) is spherical if and only if every connected component of the Coxeter graph on \(I\) is in the list of [[finite-coxeter-classification]], if and only if \(\operatorname{B}\) restricted to \(\operatorname{span}\{\alpha_s:s\in I\}\) is positive definite.

## Intuition

\(w_I\) flips the whole fundamental chamber of \(W_I\) over to the opposite side, crossing each wall of \(W_I\) exactly once. Every element of \(W_I\) is “a piece” of it, so on both the left and the right it “uses up” all the descents from \(I\).

## Examples

- \(I=\{s\}\): \(w_I=s\), \(\ell=1\).
- \(A_1\times A_1\) (\(m_{st}=2\)): \(w_I=st\), \(\ell=2\).
- \(A_2\): \(w_I=sts=tst\), \(\ell=3\), \(D_L=D_R=\{s,t\}\); as a permutation it is the transposition \((13)\).
- \(I_2(m)\): \(w_I=sts\cdots\) (\(m\) letters), \(\ell=m\); for even \(m\), \(L(w_I)=\tfrac m2(L(s)+L(t))\), and for odd \(m\), \(L(w_I)=mL(s)\).
- \(A_3\): \(w_0=s_1s_2s_1s_3s_2s_1\), \(\ell=6\); conjugation by \(w_0\) swaps \(s_1\leftrightarrow s_3\) and fixes \(s_2\) (in \(S_4\), \(w_0\) is the reversal permutation 4321).
- Chen–Hu Example 5.3: the spherical subsets of maximal length are \(\{s_2,s_3,s_4\}\cong A_3\) and \(\{s_1,s_2\}\cong I_2(6)\), both of length 6, so \(N(W)=6\); \(\{s_1,s_2,s_3\}\cong\widetilde G_2\) is not spherical. Taking \(L(s_1)=a\), \(L(s_2)=L(s_3)=L(s_4)=b\), their weights are \(6b\) and \(3a+3b\) respectively, and \(N_L(W)=\max\{3a+3b,6b\}\) (project report `example-5.3-finite-state-proof.md`).

## Role in the problem

- The definition of [[nlw-candidate]]; [[nlw-lower-bound]]: in \(T_{w_I}^2\) the coefficient of \(T_{w_I}\) has degree exactly \(L(w_I)\) ([[longest-element-square]]; the proof uses “every letter of \(I\) is a right descent of \(w_I\)”), so \(N_L(W)\) cannot be smaller.
- [[sandwich-necessary]] takes an \(I\) with \(\ell(w_I)=N(W)\), and uses \(D_R(w_I)=I\), the fact that \(xw_I\) is the longest element of its coset, and \(\mathcal{T}(w_I)={}^IW\). The gate formulation of [[sandwich-cone-type]] is: \(w_I\) is the unique shortest cone-type representative whose right descent set is exactly \(I\).
- [[finite-stabilizer]]: when \(I\) is spherical, the face \(C_I\) lies in \(U^\circ\).
- [[large-label-tail]]: in rank 4, when the maximal finite label \(M\) is large, the \(I\) attaining \(N(W)\) can only be \(I_2(M)\), \(A_1\times I_2(M)\), or a tied \(A_1\times I_2(M-1)\).

## Common pitfalls

- “A spherical subset maximal under inclusion” is not the same as “\(\ell(w_I)=N(W)\)”. In affine \(\widetilde C_2\) (\(m_{12}=m_{23}=4\), \(m_{13}=2\)), \(\{s_1,s_3\}\) is maximal under inclusion, but \(\ell(w_I)=2<N(W)=4\), and sandwich fails here (project report `maximal-spherical-sandwich.md`).
- As an element of \(W\), \(w_I\) has descent set exactly \(I\), never larger.
- Notation: Lusztig 2003 writes \(w_0^I\), Chen–Hu write \(w_I\); the \(w_J\) of Björner–Brenti sometimes denotes the parabolic component rather than the longest element.

## Sources

- Lusztig 2003 Lemma 9.8, §11.1–11.2, §13.4.
- Björner–Brenti 2005 Chapter 2 (properties of the longest element).
- Chen–Hu v10 §1.1 (definition of \(N_L(W)\)), §5 (\(N(W)\)), Example 5.3.
- Project reports `maximal-spherical-sandwich.md`, `example-5.3-finite-state-proof.md`.
