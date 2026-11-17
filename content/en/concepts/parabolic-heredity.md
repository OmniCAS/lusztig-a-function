## Statement

For \(w\in W\), let \(\operatorname{supp}(w)\) be the set of generators occurring in a reduced word of \(w\). By [[matsumoto-theorem]], braid relations do not change the letters that occur, so it does not depend on the choice of the reduced word.

Call \((W,I,x,y)\) a **sandwich counterexample** if \(I\subseteq S\) is spherical, \(\ell(w_I)=N(W)\), \(x\in W^I\), \(y\in{}^IW\), and \(\ell(xw_Iy)<\ell(x)+\ell(w_I)+\ell(y)\) (see [[sandwich-necessary]]).

**Lemma (parabolic heredity, LeanProver).** Let \((W,I,x,y)\) be a sandwich counterexample and set
\[
J=I\cup\operatorname{supp}(x)\cup\operatorname{supp}(y).
\]
Then in the Coxeter system \((W_J,J)\), \((W_J,I,x,y)\) is still a sandwich counterexample; in particular \(N(W_J)=\ell(w_I)=N(W)\), i.e. \(I\) still attains the maximal length in \(W_J\).

### Proof

By [[parabolic-subgroup]], \((W_J,J)\) is a Coxeter system whose length function is the restriction of the length function of \(W\). \(x,y,w_I\) all lie in \(W_J\), so the conditions \(\ell(xs)>\ell(x)\) (\(s\in I\)) and the failing inequality are exactly the same in \(W_J\) as in \(W\); that is, \(x\in W_J^{\,I}\), \(y\in{}^IW_J\), and the sandwich fails. Finally, the spherical subsets of \(J\) are also spherical subsets of \(S\), so \(N(W_J)\le N(W)=\ell(w_I)\); and \(I\subseteq J\), so \(N(W_J)\ge\ell(w_I)\). \(\square\)

**Corollary 1 (a minimal counterexample has full support).** If sandwich counterexamples exist, take one of minimal rank \(|S|\); then \(I\cup\operatorname{supp}(x)\cup\operatorname{supp}(y)=S\).

**Corollary 2 (combined with the literature).** For any sandwich counterexample, the Coxeter matrix of \(W_J\) contains both the label 2 and the label 3, and \(|J|\ge4\). Reason: according to the project's reading of the literature, [[xi-2012-complete-graph]] (no label 2, i.e. complete graphs), [[li-shi-2019-no-three]] (no label 3) and [[zhou-2013-rank-three]] (rank 3) all prove \(\deg f_{x,y,z}\le N(W)\), and then by [[sandwich-necessary]] the sandwich holds on these classes. The cases of rank at most 2 also all fall into these classes, or are finite groups (in the finite case the only possibility is \(I=J\), \(x=y=e\)). This corollary depends on published proofs, which the project only cites and has not rechecked line by line.

**Addendum (given on this page; not written out separately in the project reports).** The Coxeter graph of a minimal counterexample is connected. If \(W=W_1\times W_2\) is reducible, then \(N(W)=N(W_1)+N(W_2)\) and \(\ell(w_I)=\ell(w_{I_1})+\ell(w_{I_2})\), so the maximum is attained on each factor; the coset conditions and the lengths add up factor by factor, so the failure must occur in one of the factors, which gives a counterexample of smaller rank.

## Intuition

A sandwich failure “sees” only the generators that are actually used. The rest of the graph can only create longer spherical subsets, which would merely stop \(I\) from being maximal; and shrinking to \(W_J\) does not destroy the maximality of \(I\). So the failure property is inherited downwards, and the classical “minimal counterexample” method applies: a minimal counterexample must use all generators, and its graph must be a connected “mixed graph” (having both commuting pairs of generators and edges labelled 3).

## Examples

**The rank-4 tail.** Let the target be \(I=\{a,b\}\), \(m_{ab}=M\) (type \(I_2(M)\)), with outside vertices \(c,d\). If \(x,y\) use only \(a,b,c\), the counterexample lies in the rank-3 group \(W_{\{a,b,c\}}\), which is already covered by Zhou. So a rank-4 counterexample with core \(I_2(M)\) must have both outside vertices \(c,d\) in \(\operatorname{supp}(x)\cup\operatorname{supp}(y)\).

**The shape of Example 5.3.** The core is \(\{s_1,s_2\}\cong I_2(6)\), and the outside vertices \(s_3,s_4\) are both joined to \(s_2\) with label 3 and to \(s_1\) with label 2. The matrix contains both 2 and 3 and has rank 4, so the heredity lemma cannot rule it out; it needs a dedicated certificate ([[sandwich-language-certificate]]).

## Role in the problem

- It explains why rank 4 only needs connected matrices to be scanned, and only mixed graphs to be considered. [[literature-coverage]] counts exactly along “mixed or not”: 80.5% of the rows of open tail obligations, and 95.3% of the scanned rank-4 classes, are not mixed graphs.
- It links the results for different ranks: once rank 4 is completely settled, any rank-5 counterexample must have full support. This can be used to prune cone certificates and rank-5 searches.

## Common pitfalls

- Heredity only goes downwards: a counterexample in \(W_J\) (with \(I\) maximal in \(W_J\)) is not necessarily a counterexample in \(W\), because in the larger \(W\) the subset \(I\) may no longer attain \(N(W)\).
- \(J\) is determined by the supports of this triple; it is not an arbitrary parabolic subgroup of \(W\).
- The “mixed graph” conclusion comes from theorems in the literature plus LeanProver's necessity theorem; it is not a purely combinatorial fact.

## Sources

- LeanProver discussion, 2026-10-15, rereading the literature. The argument has so far not been written into the main project's `progress.md` or any report; the 2026-10-15 entry of `progress.md` records only the label-23 addendum and the literature-coverage statistics.
- Main project report `reports/large-label-tail-literature-coverage-all-outside-v2.md` (statistics on mixed graphs)
- Main project `progress.md` 2026-10-15 (Xi, Zhou, Shi–Yang and Li–Shi all prove statements of the form \(\deg f\le N(W)\))
- Björner–Brenti 2005 §2.4 (lengths in parabolic subgroups)
