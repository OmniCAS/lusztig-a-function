## Statement

Notation (Chen–Hu v10 Appendix B): \(N(w)=\{\alpha\in\Phi^+:w\alpha\in\Phi^-\}\), \(|N(w)|=\ell(w)\) ([[inversion-set]]). For \(\alpha,\beta\in\Phi\), “\(\alpha\) dominates \(\beta\)” (written \(\alpha\operatorname{dom}\beta\)) means: for all \(w\in W\), \(w\alpha\in\Phi^-\) implies \(w\beta\in\Phi^-\). This is a partial order on \(\Phi\) ([[dominance-order]]; Brink–Howlett 1993, Fu 2012).

**Lemma B.2** (all three parts are cited from the literature)

1. (Fu 2012 Lemma 3.2(ii)) The dominance order is \(W\)-invariant: if \(\alpha\operatorname{dom}\beta\), then \(w\alpha\operatorname{dom}w\beta\) for every \(w\in W\).
2. (Fu 2012 Lemma 3.2(v)) \(B(\alpha,\beta)\ge1\) if and only if \(\alpha\operatorname{dom}\beta\) or \(\beta\operatorname{dom}\alpha\). (The paper does not state the range of \(\alpha,\beta\); in Appendix B it is applied only to positive roots.)
3. (Björner–Brenti 2005 Lemma 4.7.4) Let \(\beta\in\Phi^+\) and \(s\in S\). Then \(\beta\operatorname{dom}\alpha_s\) if and only if \(B(\beta,\alpha_s)\ge1\).

**Lemma B.3** (proved in the paper). If \(w\in W\) and \(\alpha,\beta\in N(w)\), then \(B(\alpha,\beta)>-1\).

Proof: otherwise there are infinitely many positive roots of the form \(\lambda\alpha+\mu\beta\) (\(\lambda,\mu\ge0\)) (the paper cites Björner–Brenti 2005 Proposition 4.5.4). \(w\) sends all of them to negative roots, so they all lie in \(N(w)\), contradicting the finiteness of \(N(w)\).

**Corollary** (not stated separately in the paper; it follows directly from Lemma B.2(2) and Lemma B.3). Let \(\mathcal{Q}\subseteq N(w)\). Then

\[
\mathcal{Q}\ \text{is 2-spherical}\iff\mathcal{Q}\ \text{is a dominance antichain (no two elements are comparable)}.
\]

Reason: for two distinct roots of \(N(w)\), Lemma B.3 gives \(B(\alpha,\beta)>-1\). So \(|B(\alpha,\beta)|<1\iff B(\alpha,\beta)<1\), and by Lemma B.2(2) the latter holds if and only if \(\alpha,\beta\) are not comparable.

**A fact that follows directly from the definition.** If \(\alpha\in N(w)\), \(\beta\in\Phi^+\) and \(\alpha\operatorname{dom}\beta\), then \(\beta\in N(w)\). In other words, \(N(w)\) is “closed downwards” under dominance.

## Intuition

Inside one inversion set, the inner product of two roots cannot be \(\le-1\): otherwise they would generate infinitely many roots that are also flipped by \(w\). So “not 2-spherical” can happen in only one way, namely \(B\ge1\), and this means exactly that the two roots are comparable for dominance, one “blocking” the other.

So looking for large 2-spherical sets in \(N(w)\) is the same as looking for large dominance antichains.

## Examples

**Finite type.** \(B\) is positive definite, and distinct positive roots (unit vectors) satisfy \(B(\alpha,\beta)<1\). By Lemma B.2(2), dominance is trivial on \(\Phi^+\), and every \(N(w)\) is an antichain. For example, in \(A_2\), \(N(w_0)=\Phi^+\) has size 3 and is 2-spherical.

**Infinite dihedral, \(w=st\).** \(N(st)=\{\alpha_t,\ t\alpha_s\}=\{\alpha_t,\ \alpha_s+2\alpha_t\}\), and \(B(\alpha_t,\alpha_s+2\alpha_t)=-1+2=1\). By Lemma B.2(3), \(\alpha_s+2\alpha_t\operatorname{dom}\alpha_t\). So \(N(st)\) is a chain, and its largest 2-spherical subsets have only one element. This agrees with “a maximal intersecting set in the infinite dihedral group has only 1 wall”.

## Role in the problem

These two lemmas are all the tools of the proof of [[appendix-b-theorem]]:

- Lemma B.3 gives the lower bound \(B>-1\);
- for \(\alpha\in N(y)\) and \(\alpha_s\notin N(y)\), Lemma B.2(3) gives the upper bound \(B(\alpha,\alpha_s)<1\);
- Lemma B.2(1)(2) are used to pass dominance relations between the propagation layers.

The corollary (2-spherical \(\iff\) antichain) is the basis of LeanProver's [[dominance-antichain-filter]].

## Common pitfalls

- In Lemma B.2(2), \(B\ge1\) corresponds to comparability; \(B\le-1\) corresponds to no dominance relation at all. Lemma B.3 is exactly what rules out the latter.
- The corollary holds only inside one and the same \(N(w)\). For a general set of positive roots, being 2-spherical also requires ruling out \(B\le-1\).

## Sources

- Chen–Hu v10 Appendix B: the definition of dominance, Lemma B.2, Lemma B.3.
- Fu 2012 (J. Algebra 366) Lemma 3.2(ii)(v); Björner–Brenti 2005 Lemma 4.7.4, Proposition 4.5.4; Brink–Howlett 1993.
