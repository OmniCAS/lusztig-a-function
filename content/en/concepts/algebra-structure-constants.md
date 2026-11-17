## Content

Let \(R\) be a commutative ring (on this site \(R=\mathcal A=\mathbb Z[v,v^{-1}]\)). An associative \(R\)-algebra \(H\) is an \(R\)-module with an \(R\)-bilinear, associative multiplication. If \(H\) is a free \(R\)-module with basis \(\{b_i\}_{i\in I}\), then

\[
b_ib_j=\sum_k c_{ij}^k\,b_k,\qquad c_{ij}^k\in R,
\]

and for each pair \((i,j)\) only finitely many \(c_{ij}^k\ne0\). The coefficients \(c_{ij}^k\) are called structure constants. By bilinearity, the structure constants determine the whole multiplication; associativity is equivalent to \(\sum_kc_{ij}^kc_{kl}^m=\sum_kc_{jl}^kc_{ik}^m\) for all \(i,j,l,m\).

The structure constants depend on the choice of basis: when the basis is changed, the structure constants change accordingly.

## Intuition

The structure constants are the “multiplication table” of the algebra in a given system of coordinates. Any question about “how large” a multiplication is (for example, the degrees of the coefficients) first requires saying which basis is meant.

## Examples

The Hecke algebra of rank 1 (\(W=\{e,s\}\)) has basis \(T_e,T_s\), with \(T_sT_s=T_e+\xi_sT_s\), where \(\xi_s=v^{L(s)}-v^{-L(s)}\). So \(f_{s,s,e}=1\) and \(f_{s,s,s}=\xi_s\).

Switching to the KL basis \(c_s=T_s+v^{-L(s)}T_e\) (in Lusztig 2003 §7.2, \(c_i=T_i+v^{-L_i}\)), a direct computation gives \(c_s^2=(v^{L(s)}+v^{-L(s)})c_s\), i.e. \(h_{s,s,s}=v^{L(s)}+v^{-L(s)}\). The two bases give two different families of structure constants; here the degrees happen to be \(L(s)\) in both cases.

## Role in the problem

- [[structure-constants-f]]: the structure constants of the standard basis, \(T_xT_y=\sum_zf_{x,y,z}T_z\) (Chen–Hu v10 equation (1.1), Lusztig 2003 §13.1). Chen–Hu Theorem 1.3 is a statement about them.
- [[kl-structure-constants]]: \(c_xc_y=\sum_zh_{x,y,z}c_z\); the [[a-function]] is defined by them.
- [[a-function-vs-degree]]: transferring a degree bound for \(f\) to \(h\) relies on the triangular change of basis between the two bases (Lusztig 2003 §13.1(a)–(c), Lemma 13.5).

## Sources

- Standard algebra textbooks.
- Lusztig 2003 §7.2, §13.1, Lemma 13.5.
- Chen–Hu v10 equation (1.1).
