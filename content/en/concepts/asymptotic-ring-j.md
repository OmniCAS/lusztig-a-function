## Definition

Lusztig 2003 §18.1 assumes that \((W,S,L)\) is bounded and that [[lusztig-p1-p15|P1–P15]] hold; §18.3 lets \(J\) be the free abelian group with basis \(\{t_w\}_{w\in W}\), and define

\[
t_xt_y=\sum_{z\in W}\gamma_{x,y,z^{-1}}\,t_z ,
\]

where \(\gamma_{x,y,z^{-1}}\in\mathbb Z\) is the leading coefficient of \(h_{x,y,z}\) at \(v^{a(z)}\) (see [[a-function]]). The sum is finite, because \(\gamma_{x,y,z^{-1}}\ne 0\Rightarrow h_{x,y,z}\ne 0\).

- **Associativity** (§18.3): by P8 and P4, the two sides of the identity to be verified can be nonzero only when \(a(x)=a(y)=a(u)=a(u')\); in that case one compares the coefficients of \(v^{2a}\) on the two sides of \((c_xc_y)c_u=c_x(c_yc_u)\).
- **Unit**: if \(\mathcal D\) is finite, \(\sum_{d\in\mathcal D}n_dt_d\) is the unit (for \(n_d=\pm1\) see P5); when \(W\) is tame (finite or affine), \(\mathcal D\) is finite (Theorem 18.2). Otherwise there are only the “generalized units” \(\{t_d\}\).
- For a commutative ring \(A\), put \(J_A=A\otimes J\).

## Intuition

\(J\) is the limit of the Hecke algebra in which “only the leading terms are kept”: in \(c_xc_y\), replace the coefficient of each \(c_z\) by its integer coefficient at the highest possible degree \(v^{a(z)}\). By P8, when \(\gamma_{x,y,z}\ne 0\) the elements \(x,y,z\) lie in the same two-sided [[cells|cell]], so the parts belonging to different two-sided cells multiply to zero, and \(J\) decomposes as a direct sum of ideals indexed by the two-sided cells. Under the assumption that \(\mathcal D\) is finite (from §18.8 on), Lusztig 2003 Theorem 18.9 constructs a homomorphism of \(\mathcal A\)-algebras with 1, \(\phi:\mathcal H\to J_{\mathcal A}\), which is used to compare the representations of the two.

## Examples

**Rank 1**, \(L(s)=a>0\). \(h_{1,1,1}=1\), \(h_{1,s,s}=h_{s,1,s}=1\), \(h_{s,s,s}=v^a+v^{-a}\), \(h_{s,s,1}=0\); \(a(1)=0\), \(a(s)=a\). Hence \(\gamma_{1,1,1}=1\) and \(\gamma_{s,s,s}=1\), while \(\gamma_{1,s,s}=0\) (the coefficient of \(h_{1,s,s}=1\) at \(v^a\) is 0). This gives
\[
t_1^2=t_1,\qquad t_s^2=t_s,\qquad t_1t_s=t_st_1=0,
\]
i.e. \(J\cong\mathbb Z\times\mathbb Z\), with unit \(t_1+t_s\) (\(\mathcal D=\{1,s\}\), \(n_1=n_s=1\)).

**The cell \(\{w_0\}\) of \(I_2(m)\).** \(h_{w_0,w_0,w_0}=\sum_{y}v^{2L(y)-L(w_0)}\) has leading coefficient 1, so \(t_{w_0}^2=t_{w_0}\).

## Role in the problem

P1–P15 each play a part in \(J\): P2, P3, P5, P7 give the unit \(\sum_{d\in\mathcal D}n_dt_d\), P8 gives the decomposition by two-sided cells, and P15 gives the commutation between the actions of \(H\) and of \(J\). These deductions are written out in [What P1–P15 say](#/p1-p15-guide); in Lean P1–P15 are only stated, not proved.

- \(J\) is one of the main reasons why boundedness is needed. Lusztig 2020, right after Problem (b) (existence of some bound), poses Problem (c): show that the multiplication above is associative (in general without unit); he points out that (c) is known, and that \(J\) has a unit, when \(W\) is a Weyl group or an affine Weyl group and \(L=\ell\).
- [[chen-hu-main-theorem|Chen–Hu Theorem 1.3]] makes \(a\) and \(\gamma\) well defined for all positively weighted Coxeter groups of finite rank. For equal parameters, combined with Lusztig 2003 §15 (P1–P15 hold under the boundedness assumption), \(J\) is an associative ring; this is a direct combination of two proved results, and the introduction of the paper only says that “the definition of \(J\) needs boundedness and P1–P15”. In the general case of unequal parameters, associativity still depends on the unproved P1–P15.
- Xi 2012 §1.7, under the assumption that “\(a\) is bounded by some \(\ell(w_0)\)”, uses \(\Omega=\{a=\ell(w_0)\}\) (contained in the lowest two-sided cell; that the two are equal is Xi's conjecture in §1.8) to define an associative ring \(J_\Omega\), and points out that it has in general no unit, because \(\Omega\) often contains infinitely many left cells. See [[lowest-two-sided-cell]].

## Common pitfalls

- With boundedness alone one can write down \(\gamma\) and the multiplication table above, but associativity needs P1–P15 (at least P4 and P8).
- Index convention: the coefficient of \(t_z\) in \(t_xt_y\) is \(\gamma_{x,y,z^{-1}}\), not \(\gamma_{x,y,z}\); the cyclic symmetry \(\gamma_{x,y,z}=\gamma_{y,z,x}\) of P7 is stated in this convention.

## Sources

- Lusztig 2003 (arXiv v2) §13.6(c), Conjectures 14.2 (P4, P5, P7, P8), §18.1–18.3, Theorem 18.2, §18.9.
- Lusztig 2020 (arXiv:2006.08535) §2 Problems (b)(c).
- Chen–Hu v10 §1.1, item (3) of “instances”.
- Xi 2012 §1.7.
