## Definition

Let \((W,S)\) be a [[coxeter-system]]. The length of \(w\in W\) is

\[
\ell(w)=\min\{q\ge0:\ w=s_1s_2\cdots s_q,\ s_i\in S\}.
\]

A word \((s_1,\dots,s_q)\) whose product is \(w\) and whose number of letters is \(q=\ell(w)\) is called a reduced expression of \(w\) (also called a reduced word).

Basic properties:

- \(\ell(e)=0\), \(\ell(s)=1\), \(\ell(w^{-1})=\ell(w)\), \(\ell(ww')\le\ell(w)+\ell(w')\);
- for \(s\in S\), \(\ell(sw)=\ell(w)\pm1\) and \(\ell(ws)=\ell(w)\pm1\), never equal (because \(\operatorname{sgn}(w)=(-1)^{\ell(w)}\), Lusztig 2003 Lemma 1.2);
- every contiguous segment of a reduced word is again a reduced word.

**Length additivity** means \(\ell(ww')=\ell(w)+\ell(w')\); equivalently, concatenating reduced words of \(w\) and \(w'\) gives a reduced word of \(ww'\). Geometrically, \(\ell(w)\) equals the number of positive roots that \(w\) turns into negative roots ([[inversion-set]]), and also the number of root hyperplanes separating \(C\) and \(wC\) ([[chamber-distance]]).

## Intuition

\(\ell(w)\) is the distance from \(w\) to \(e\) in the Cayley graph; a reduced word is a shortest path without detours. In the chamber picture, a reduced word corresponds to a gallery from \(C\) to \(wC\) that crosses a new wall at each step and never turns back; a word that is not reduced means that some wall is crossed twice, and these two steps can be deleted together — this is exactly the deletion condition ([[exchange-condition]]).

## Examples

- \(A_2=S_3\), \(s=(12)\), \(t=(23)\): \(\ell(st)=\ell(ts)=2\), \(\ell(sts)=3\). \(sts=tst\) are two reduced words of the same element; \(stts\) equals \(e\) and is not a reduced word.
- In \(S_n\), \(\ell(w)\) equals the number of inversions \(\#\{i<j:w(i)>w(j)\}\). The longest element \(s_1s_2s_1s_3s_2s_1\) of \(A_3\) corresponds to the permutation 4321, with 6 inversions.
- The infinite dihedral group: every element has exactly one reduced word (the alternating word), and lengths are unbounded.

## Role in the problem

- The [[weight-function]] and the [[hecke-algebra]] both take length additivity as their condition: when \(\ell(ww')=\ell(w)+\ell(w')\), \(L(ww')=L(w)+L(w')\) and \(T_wT_{w'}=T_{ww'}\).
- The [[deletion-expansion]] starts from a reduced word \(y=s_1\cdots s_k\) of \(y\); the condition defining a [[deletion-sequence]] is Chen–Hu v10 equation (1.3).
- [[cone-types]] \(\mathcal{T}(w)=\{v:\ell(wv)=\ell(w)+\ell(v)\}\) and the sandwich proposition \(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\) are both statements of length additivity.
- [[nlw-candidate]]: for equal parameters, \(N(W)=\max\ell(w_I)\).

## Common pitfalls

- \(\ell\) depends on the generating set \(S\); it is not an invariant of the abstract group.
- “\(\ell(xw_I)=\ell(x)+\ell(w_I)\) and \(\ell(w_Iy)=\ell(w_I)+\ell(y)\)” does not imply additivity of all three terms; see [[coset-representatives]].

## Sources

- Lusztig 2003 §1.1, Lemma 1.2.
- Björner–Brenti 2005 Chapter 1; Humphreys 1990 §5.2, §5.6.
- Chen–Hu v10 §1.1.
