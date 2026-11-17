## Statement

Write \(\xi_s:=v^{L(s)}-v^{-L(s)}\) (\(s\in S\)). For \(x,y\in W\), Chen–Hu v10 Appendix B writes (equation (B.1))

\[
T_xT_y=\sum_{z\in W}f_zT_z ,
\]

where \(f_z\) is a polynomial in the variables \(\{\xi_s:s\in S\}\). Counting each \(\xi_s\) as degree one, \(\deg f_z\) denotes the degree of \(f_z\) as a polynomial in the \(\xi_s\). By (1.2), \(f_z=\sum_{z_I=z}\prod_n\xi_{s_{i_n}}\) is a polynomial with nonnegative integer coefficients, so \(\deg f_z\) is exactly the maximal length \(p\) of the admissible deletion sequences with \(z_I=z\), and it cannot drop through cancellation. The inversion set is written \(N(w)=\{\alpha\in\Phi^+:w\alpha\in\Phi^-\}\).

**Theorem B.1.** If \(f_zT_z\) is a term of (B.1), then there is a [[two-spherical-set|2-spherical set]] \(\mathcal{Q}_z\subseteq N(y)\cap N(z)\) with \(|\mathcal{Q}_z|=\deg f_z\).

The paper calls it a reformulation of Theorem 1.4. The beginning of Appendix B notes that the content is based on the comments of another anonymous referee, and that the proof is “mostly given by the referee”.

### Idea of the proof (induction on \(\ell(y)\))

**Base.** For \(y=e\) take \(\mathcal{Q}_z=\varnothing\); for \(y=s\) take \(\mathcal{Q}_z=\varnothing\) or \(\{\alpha_s\}\).

**Induction step.** Suppose the statement holds for \(y\), and let \(s\in S\) with \(ys>y\) (hence \(\alpha_s\notin N(y)\)). Then

\[
T_xT_{ys}=\sum_zf_zT_{zs}+\sum_{z:\ zs<z}\xi_sf_zT_z .
\]

Since the coefficients are nonnegative, after collecting like terms the degree equals the maximum of the degrees of the individual terms, so one can treat the terms one at a time (the paper does not say this explicitly).

**(I) The term \(f_zT_{zs}\).** Take \(\mathcal{Q}'=s\mathcal{Q}_z\). The paper leaves the details to the reader; here is the check: for \(\alpha\in\mathcal{Q}_z\subseteq N(y)\), since \(\alpha_s\notin N(y)\), we have \(\alpha\neq\alpha_s\), so \(s\alpha\in\Phi^+\); moreover \(ys(s\alpha)=y\alpha\in\Phi^-\) and \(zs(s\alpha)=z\alpha\in\Phi^-\); and \(s\) preserves \(B\).

**(II) The term \(\xi_sf_zT_z\) (\(zs<z\)).** One needs \(\mathcal{Q}'\) such that: (i) it is 2-spherical; (ii) \(|\mathcal{Q}'|=|\mathcal{Q}_z|+1\); (iii) \(\mathcal{Q}'\subseteq N(ys)\cap N(z)\). The construction is parallel to that of Theorem 3.1: split \(\mathcal{Q}_z\) as \(\mathcal{A}\sqcup\mathcal{B}\) and set (equation (B.2))

\[
\mathcal{Q}':=\mathcal{A}\cup s\mathcal{B}\cup\{\alpha_s\},
\]

\[
\mathcal{A}_0:=\{\alpha\in\mathcal{Q}_z:\ s\alpha\notin N(z)\},\qquad
\mathcal{A}_i:=\{\gamma\in\mathcal{Q}_z\setminus(\mathcal{A}_0\sqcup\cdots\sqcup\mathcal{A}_{i-1}):\ |B(s\gamma,\beta)|\ge1\ \text{for some}\ \beta\in\mathcal{A}_{i-1}\}.
\]

Take the smallest \(l\) such that \(\mathcal{A}_i=\varnothing\) for \(i>l\), and set \(\mathcal{A}:=\bigsqcup_{i=0}^{l}\mathcal{A}_i\), \(\mathcal{B}:=\mathcal{Q}_z\setminus\mathcal{A}\).

Here \(\mathcal{A}\) consists of the roots that “must stay in place”: if \(\mathcal{A}_0\) were moved by \(s\), it would leave \(N(z)\); if \(\mathcal{A}_i\) were moved, it would break 2-sphericity together with \(\mathcal{A}_{i-1}\), which stays. The tools for verifying the three properties all come from [[inversion-set-inner-products]]:

- **(i)** By the closure definition of \(\mathcal{A}\), \(\mathcal{A}\cup s\mathcal{B}\) is 2-spherical. For \(\alpha\in\mathcal{Q}_z\): from \(\alpha,\alpha_s\in N(z)\) and Lemma B.3 one gets \(B(\alpha,\alpha_s)>-1\); from \(y\alpha\in\Phi^-\), \(y\alpha_s\in\Phi^+\) and Lemma B.2(3) one gets \(B(\alpha,\alpha_s)<1\) (otherwise \(\alpha\operatorname{dom}\alpha_s\)). The same holds for the roots of \(s\mathcal{Q}_z\).
- **(ii)** \(\alpha_s\notin\mathcal{A}\) (since \(\mathcal{A}\subseteq N(y)\)) and \(\alpha_s\notin s\mathcal{B}\) (since \(\mathcal{B}\subseteq\Phi^+\)). \(\mathcal{A}_0\cap s\mathcal{B}=\varnothing\) follows from the definition of \(\mathcal{A}_0\) and \(\mathcal{B}\subseteq N(z)\); for \(i>0\), \(\mathcal{A}_i\cap s\mathcal{B}=\varnothing\) follows from the definition of \(\mathcal{A}_i\) and the 2-sphericity of \(\mathcal{Q}_z\).
- **(iii)** In three steps.
  - Step 1: \(\mathcal{A}\subseteq N(z)\), \(s\mathcal{B}\cup\{\alpha_s\}\subseteq N(ys)\cap N(z)\).
  - Step 2: \(\mathcal{A}_0\cup\mathcal{A}_1\subseteq N(ys)\), together with the signs: \(B(\alpha,\alpha_s)>0\) for \(\alpha\in\mathcal{A}_0\) (equation (B.3)), and \(B(\beta,\alpha_s)<0\) for \(\beta\in\mathcal{A}_1\) (equation (B.5)).
  - Step 3: induction on \(i\). Let \(\delta\in\mathcal{A}_i\), \(\gamma\in\mathcal{A}_{i-1}\) with \(|B(\delta,s\gamma)|\ge1\). If \(i\) is even, then \(\delta\operatorname{dom}s\gamma\) and \(B(\delta,\alpha_s)>0\); if \(i\) is odd, then \(s\gamma\operatorname{dom}\delta\) and \(B(\delta,\alpha_s)<0\); and in all cases \(\delta\in N(ys)\). The direction of dominance and the sign of \(B(\cdot,\alpha_s)\) alternate from layer to layer.

## Intuition

Each time the Hecke multiplication multiplies on the right by a \(T_s\), there are two cases:

- no deletion ((I)): all the existing roots are moved by \(s\);
- deletion ((II)): the new root \(\alpha_s\) is added, and at the same time, in order to stay in \(N(z)\) and remain 2-spherical, some of the roots stay in place (\(\mathcal{A}\)) while the others are moved by \(s\) (\(\mathcal{B}\to s\mathcal{B}\)).

**Comparison with §3** (an observation of this page). Applying \(s\) to the whole of \(\mathcal{Q}'\) (pairwise inner products do not change) gives \(s\mathcal{A}\cup\mathcal{B}\cup\{-\alpha_s\}\). The corresponding set of hyperplanes is \(\{H_{s\alpha}\}_{\alpha\in\mathcal{A}}\cup\{H_\beta\}_{\beta\in\mathcal{B}}\cup\{H_{\alpha_s}\}\), which has exactly the shape \(\sigma_n(\mathfrak{A})\cup\mathfrak{B}\cup\{H_n\}\) of §3 ([[repair-construction]]). That in Appendix B “\(\mathcal{A}\) stays in place and \(\mathcal{B}\) is reflected” is only a matter of a different frame of reference.

**Relation to Theorem 1.4.**

- **The part needed for the main theorem.** Every admissible \(I\) satisfies \(p\le\deg f_{z_I}=|\mathcal{Q}_{z_I}|\le N'(W)\), because 2-spherical sets correspond to intersecting sets.
- **Additional location information.** \(\mathcal{Q}_z\subseteq N(y)\cap N(z)\). Combined with the corollary “inside one inversion set, 2-spherical \(\iff\) dominance antichain”, this gives: \(\deg f_z\) is at most the size of a largest dominance antichain in \(N(y)\cap N(z)\).
- **Different granularity.** B.1 gives only one set for each \(z\) (corresponding to the largest \(p\)), whereas Theorem 1.4 gives one for every deletion sequence.
- **Different language.** §3 uses separation relations between chambers and the convexity of \(U^\circ\); Appendix B uses inversion sets and dominance.

## Examples

**\(A_2\), \(x=y=w_0\).** From the example on [[deletion-sequence]]:

- \(f_{w_0}=\xi+\xi^3\), of degree 3. \(N(y)\cap N(w_0)=\Phi^+\); take \(\mathcal{Q}=\Phi^+\).
- \(f_{st}=\xi^2\). \(N(st)=\{\alpha_t,\alpha_s+\alpha_t\}\); take \(\mathcal{Q}=N(st)\).
- \(f_s=\xi\): take \(\mathcal{Q}=\{\alpha_s\}\); \(f_e=1\): take \(\mathcal{Q}=\varnothing\).

**Infinite dihedral, \(x=ts\), \(y=st\).** \(T_{ts}T_{st}=T_e+\xi T_t+\xi T_{tst}\).

- \(N(y)=\{\alpha_t,\alpha_s+2\alpha_t\}\), \(N(tst)=\{\alpha_t,\alpha_s+2\alpha_t,2\alpha_s+3\alpha_t\}\).
- \(N(y)\cap N(tst)\) has two roots, but they are comparable for dominance (inner product 1), so the largest 2-spherical subsets have only 1 element, which is exactly \(\deg f_{tst}=1\).

## Role in the problem

It gives a root-system version of Theorem 1.4, with the location information \(\mathcal{Q}_z\subseteq N(y)\cap N(z)\). For LeanProver, a sandwich counterexample would require a dominance antichain of size \(\ge N(W)+1\) in some \(N(y)\cap N(z)\); this is the starting point of [[dominance-antichain-filter]], which is currently an unverified idea.

## Common pitfalls

- **\(\deg f_z\) is the degree as a polynomial in the \(\xi_s\)** (equal to the maximal number of deletions), not the \(v\)-degree. For the \(v\)-degree one still has to multiply by the various \(L(s)\): \(\deg_vf_z\le L_m\deg f_z\).
- **The roles of the letters are the opposite of §3.** In Appendix B it is \(\mathcal{A}\) that stays in place and \(\mathcal{B}\) that is acted on by \(s\); in §3 it is \(\mathfrak{A}\) that is reflected and \(\mathfrak{B}\) that is kept.
- **Origin.** It was supplied by a referee and is published as part of the paper (proved in the paper), but it is not part of Chen–Hu's original proof; the two proofs are independent of each other.

## Sources

- Chen–Hu v10 Appendix B: Theorem B.1, equations (B.1)–(B.5), Lemma B.2, Lemma B.3; the note on the referee at the beginning of the appendix.
- Chen–Hu v10 the last sentence of §1.3: the content of the appendices was supplied by the anonymous referees.
