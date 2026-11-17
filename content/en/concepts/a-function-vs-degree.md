## Statement

Let \((W,S,L)\) be a positively weighted Coxeter system and \(c\ge 0\) an integer. The following two statements are equivalent:

1. \(c\) is a bound: \(\deg f_{x,y,z}\le c\) for all \(x,y,z\);
2. \(\deg h_{x,y,z}\le c\) for all \(x,y,z\).

When \((W,S,L)\) is bounded, condition 2 says exactly “[[a-function|\(a(z)\)]] \(\le c\) for all \(z\)”. Therefore

\[
\max_{z\in W}a(z)=\min\{N:\ N\text{ is a bound}\}=\max_{x,y,z}\deg f_{x,y,z}.
\]

Shi–Yang 2016 write this as \(a(W)=b(W)\).

The two directions are found in different places in the literature and under different assumptions:

- **1 ⇒ 2**: Lusztig 2003 Lemma 13.5, valid for any \(W\) and \(L(s)>0\). This is the direction Chen–Hu use to get “the \(a\)-function is bounded” from Theorem 1.3.
- **2 ⇒ 1**: Xi 2012 §1.4(a) and Zhou 2013 §1.2 both state “the \(a\)-function is bounded by the constant \(c\) if and only if \(\deg f_{w,u,v}\le c\) for all \(w,u,v\)”, marked as known (citing Lusztig 1987, i.e. *Cells in affine Weyl groups II*), and Xi adds that it is “easy to verify”; neither paper writes out a proof, and both work only with equal parameters \(L=\ell\). In the weighted case, Shi–Yang 2016 equation (3.2.1) obtains \(a(W)=b(W)\) by citing Shi–Yang 2015 Lemma 2.1; the original of the latter is not available locally and has not been checked. The reasoning below holds for any positive weights.

## Intuition

The two bases are related by a change of basis that is “upper triangular, with off-diagonal entries in \(v^{-1}\mathbb Z[v^{-1}]\)”:

\[
c_x=\sum_{x'\le x}p_{x',x}T_{x'},\qquad T_x=\sum_{x'\le x}q'_{x',x}c_{x'},
\]

where \(p_{x,x}=q'_{x,x}=1\) and all other \(p,q'\in v^{-1}\mathbb Z[v^{-1}]\). Multiplying by elements of \(\mathbb Z[v^{-1}]\) does not raise the top degree. Writing \(T_xT_y=\sum_z f'_{x,y,z}c_z\), Lusztig 2003 §13.1 gives (all sums are finite)

\[
f_{x,y,z}=\sum_u p_{z,u}f'_{x,y,u},\qquad f'_{x,y,z}=\sum_u q'_{z,u}f_{x,y,u},\qquad h_{x,y,z}=\sum_{x',y'}p_{x',x}p_{y',y}f'_{x',y',z}.
\]

- If all \(f\) have degree \(\le c\), then by the second formula so do the \(f'\), and by the third so do the \(h\) (Lemma 13.5).
- Conversely, expanding \(T_x,T_y\) in the \(c\)-basis gives \(f'_{x,y,z}=\sum_{x',y'}q'_{x',x}q'_{y',y}h_{x',y',z}\); if all \(h\) have degree \(\le c\), then so do the \(f'\), and by the first formula so do the \(f\).

So a “degree bound” is just the same quantity read in two different bases, and the constant carries over unchanged. This is the standard completion of what Xi calls “easy to verify”.

## Examples

\(B_2=I_2(4)\), \(L(s_1)=1\), \(L(s_2)=2\), \(L(w_0)=6\).

- Globally: \(\max\deg f=6\), attained by \(f_{w_0,w_0,w_0}\) ([[nlw-lower-bound]]); \(\max a=a(w_0)=6\) (Lusztig 2003 §13.11). The two agree, as the statement says.
- Pointwise: in a finite group \(\max_{x,y}\deg f_{x,y,z}=L(z)\) (for the upper bound see [[naive-degree-bound]]; equality is given by \(\deg f_{w_0,w_0,z}=L(z)\), Li–Shi 2019 Lemma 2.1(3)). So for \(z=s_2s_1s_2\) the standard-basis side is \(L(z)=5\), whereas \(a(z)=3\). The equivalence therefore holds only for the global maxima, and one cannot compare \(z\) by \(z\).

## Role in the problem

- Chen–Hu prove only a bound for the standard basis (Level B), and 1 ⇒ 2 immediately gives that \(a\) is bounded (Level A). See [[bound-hierarchy]].
- Both directions are certified in Lean (Lusztig 2003 Lemma 13.5 and its converse, [item](#/lean/item/kl-lemma-13-5)); with [[sharp-bound-theorem|the sharp bound theorem]] this gives \(\max_za(z)=N_L(W)\).
- The theorems of Xi and Zhou are stated in terms of the \(a\)-function, but their proofs control \(\deg f\) directly (Xi §2.9 proves \(\deg f_{x,y,z}\le a_0\), Zhou Lemma 3.12 proves \(\deg f_{x,y,z}\le m_{sr}\)) and then translate via 2 ⇔ 1. So what these papers actually give is the optimal bound in the standard basis, from which the [[sandwich-necessary|sandwich necessary condition]] can then be derived via \(T_{w_I}^2\).
- Combined with the fact that \(N_L(W)\) is a lower bound, [[lusztig-conjecture-13-4]] is equivalent to \(\max_z a(z)=N_L(W)\); for equal parameters this is Xi 1994 Question 1.13(iv).

## Common pitfalls

- Do not regard “\(a\) is bounded” as a weaker statement than “the standard basis is bounded”: the two are equivalent, with the same constant.
- The \(\tilde T_w=q^{-\ell(w)/2}T_w\) of Xi and Zhou, with degrees counted in \(q^{1/2}\), agrees with the convention of Lusztig 2003 with \(v=q^{1/2}\) and \(L=\ell\), and does not affect the statement.

## Sources

- Lusztig 2003 (arXiv v2) §13.1(a)–(c), Lemma 13.5, §13.6, §13.11.
- Xi 2012 (arXiv:1106.2424v1) §1.4(a), §2.9; Zhou 2013 (J. Algebra 384) §1.2, Lemma 3.12.
- Shi–Yang 2016 equation (3.2.1) (citing Shi–Yang 2015 Lemma 2.1; the original has not been checked).
- Li–Shi 2019 Lemma 2.1(2)–(3).
- The main project's `progress.md`, entry of 2026-10-15 (notes from rereading Xi §1.4(a) and Zhou §1.2).
