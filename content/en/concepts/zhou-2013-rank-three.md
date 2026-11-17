## Statement

**Zhou 2013, *Lusztig's a-function for Coxeter groups of rank 3*, J. Algebra 384, 169–193.** The local copy is the published version, and the numbering below follows it. Li–Shi 2019 cite the main theorem as “Theorem 3.1”; in the published version the main theorem is Theorem 2.1.

- **Scope**: \(|S|=3\), equal parameters \(L=\ell\).
- **Theorem 2.1**: the \(a\)-function of a Coxeter group of rank 3 is bounded above by the length of the longest element of some finite parabolic subgroup. The proof assumes \(W\) irreducible and infinite, \(S=\{r,s,t\}\), \(rt=tr\), \(m_{sr}\ge m_{st}\), and treats three cases (§3, §4, §5): (a) \(7\le m_{sr}<\infty\), \(m_{st}=3\); (b) \(5\le m_{sr}<\infty\), \(4\le m_{st}<\infty\); (c) \(m_{sr}=\infty\), \(3\le m_{st}<\infty\).
- The proof controls the standard basis directly: in case (a), Lemma 3.12 proves \(\deg f_{x,y,z}\le m_{sr}\) for all \(x,y,z\); in case (b), Lemma 4.7 gives the bound \(\max\{m_{sr},m_{st}\}\); in case (c), Lemma 5.12 gives the bound \(m_{st}\). The equivalence of §1.2 ([[a-function-vs-degree]]) then gives the bound for \(a\).

The remaining rank-3 cases are covered by others: finite type (\(A_3,B_3,H_3\)) is trivial; affine type (\(\widetilde A_2,\widetilde B_2,\widetilde G_2\)) is handled by [[lusztig-1985-affine|Lusztig 1985]]; the case without commuting pairs is the complete graph, handled by [[xi-2012-complete-graph|Xi 2012]]; the reducible case is handled factor by factor. This division is stated explicitly in the Remark after Theorem 2.1 (finite type, affine type, complete graphs, and, citing Belolipetsky, the case where every label is 2 or \(\infty\)). Chen–Hu cite Zhou 2013 as “the conjecture is proved in rank 3 for \(L=\ell\)”. Weighted rank 3 was proved by Gao 2022 (according to the list of Chen–Hu).

## Intuition

The rigidity of rank 3 comes from the following: in an infinite group of rank 3, the left and right descent sets of any element have at most two elements (beginning of §2, by §1.1(c)), and two descent generators necessarily generate a finite dihedral group, whose longest element can be extracted as a whole block (§1.1(d)). The chain of the proof is:

1. **Forbidden suffixes** (case (a); the notation \(w=(w_1)(w_2)\) means that lengths add): Lemma 3.1, there is no \(w=(w_1)(st)=(w_2)(sr)\); Corollary 3.2, there is no \((w_1)(srs)=(w_2)(t)\); Corollary 3.3, there is no \((w_1)(srsr)=(w_2)(t)\); Lemma 3.4, there is no \((w_1)(ts)=(w_2)(r)\). The corresponding results are Lemmas 4.1–4.3 in case (b), and Lemmas 5.1–5.4 and Corollaries 5.5–5.6 in case (c). See [[forbidden-prefix-lemmas]].
2. **Long dihedral sandwich**: Lemma 3.5 says that if \(w\in W_{\{r,s\}}\), \(\ell(w)\ge 6\) (or \(\ell(w)=5\) when \(r\notin R(w)\)) and \(r,s\notin R(x)\cup L(y)\), then \(xwy=(x)(w)(y)\), and \(R(xwy)=R(wy)\). The corresponding Lemma 4.4 in case (b) requires \(\ell(w)\ge 4\); in case (c) there are Lemma 5.7 (\(w\in W_{\{r,s\}}\), \(\ell(w)\ge4\)) and Lemma 5.8 (\(w\in W_{\{s,t\}}\), \(\ell(w)\ge3\)).
3. **Degree lemmas and case analysis**: Lemma 3.6 gives \(\deg f_{xsts,y,z}\le 1\), Lemma 3.7 gives \(\deg f_{xtr,y,z}\le 2\), and so on; Lemma 3.12 writes \(x,y\) as \(x_1w\), \(uy_1\) (\(w,u\in W_{\{r,s\}}\)) and estimates the cases \(\ell(v)=0,\dots,5\) of \(v\in W_{\{r,s\}}\) one by one, using Lemma 3.5 when \(\ell(v)\ge6\).

## Evidence and scope

### Scope

Rank 3, equal parameters. With their own method, Chen–Hu §5.3 also obtain \(N'(W)\le N(W)\) in the hyperbolic rank-3 case with equal parameters: intersecting sets correspond to pairwise intersecting lines in the hyperbolic plane, which are then counted with the angle-gap estimate \(|\theta_i-\theta_j|\ge\pi/N(W)\); some details are omitted. See [[chen-hu-special-cases]].

### Why it does not carry over directly to Example 5.3

- Example 5.3 has rank 4. The \(xw_Iy\) to be handled lie in the whole rank-4 group, and in general \(x,y\) are not in any rank-3 parabolic subgroup, so the rank-3 theorem cannot be invoked.
- The proof of Lemma 3.5 goes through the possibilities \(R(\cdot)\subseteq\{r,s,t\}\) one by one and uses “there are only three generators in all”; it is not a local lemma.
- The local forbidden suffixes cannot be used either. 3.1–3.4 require \(m_{rt}=2\), \(m_{st}=3\), \(m_{sr}\ge 7\); 4.1–4.3 require both edges at the centre \(s\) to be \(\ge 4\). In Example 5.3 the closest triple in shape, \(\{s_1,s_2,s_3\}\) (and the symmetric \(\{s_1,s_2,s_4\}\)), has labels 6, 3, 2 and is the affine \(\widetilde G_2\): \(m_{sr}=6<7\), and the centre \(s_2\) has only one edge \(\ge 4\).
- The \(A_3\) core of Example 5.3 has two 3-edges, and the left and right sides can be coupled through several braid channels, which goes beyond Zhou's classification.

## Role in the problem

- The proof gives \(\deg f\le N(W)\), so in rank 3 with equal parameters the [[sandwich-necessary|sandwich necessary condition]] holds automatically; Lemma 3.5 is a local prototype of this property in the difficult hyperbolic branch (library note `zhou-2013-rank-three.md`).
- In LeanProver's rank-4 large-label tail, one class of local configurations with attached outside vertices corresponds to Zhou's case (a) (main project `progress.md` 2026-10-15).

## Sources

- Zhou 2013 (J. Algebra 384) §1.1(c)(d), §1.2, Theorem 2.1 and the Remark after it, Lemmas 3.1–3.7, Corollaries 3.2–3.3, Lemma 3.12, Lemmas 4.1–4.4, 4.7, Lemmas 5.1–5.4, 5.7, 5.8, 5.12.
- Chen–Hu v10 §1.1, items (4) and (8) of the known cases, §5.3.
- Li–Shi 2019 §0 (citing Zhou's main theorem as Theorem 3.1, which does not match the numbering of the published version).
- Library note `zhou-2013-rank-three.md`; main project `progress.md` 2026-10-15.
