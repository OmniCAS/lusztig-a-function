## Statement

**Shi–Yang 2016, *The boundedness of the weighted Coxeter group with complete graph*, Proc. Amer. Math. Soc. 144, 4573–4581, Theorem 3.2.**

- **Assumption (\(*\))**: the Coxeter graph is complete (\(s\ne t\Rightarrow m_{st}\ge 3\) or \(\infty\)), \(L\) is an arbitrary positive weight function, and
\[
b'(W):=\max\{L(u),\ L(w_{s,t})\ :\ u,s,t\in S,\ |W_{s,t}|<\infty\}<\infty .
\]
\(S\) need not be finite.
- **Conclusion**: \((W,S,L)\) is bounded, and \(a(W)=b'(W)\), where \(a(W):=\max\deg h_{x,y,z}\).
- By (3.2.1), \(a(W)=b(W):=\max\deg f_{x,y,z}\) (citing Shi–Yang 2015 Lemma 2.1), so the theorem is equivalent to \(b(W)=b'(W)\). In a complete graph the finite parabolic subgroups have rank at most 2, so \(b'(W)=N_L(W)\): this is exactly the precise form of [[lusztig-conjecture-13-4]] on this class. The lower bound \(b'(W)\le b(W)\) is Lemma 3.6, i.e. the \(T_{w_I}^2\) argument.

This generalizes the equal-parameter result of [[xi-2012-complete-graph|Xi 2012]] to arbitrary positive weights.

## Intuition

1. **Path expansion** (Lemma 3.4, formula (3.5.1)): fix a reduced word of \(x=s_r\cdots s_1\) and multiply onto \(y\) from the left, one letter at a time starting with \(s_1\); whenever the length decreases (\(s_i\in L(y_{i-1})\)), one may stay and pick up a factor \(\xi_{s_i}\). \(f_{x,y,z}=\sum_\zeta f_\zeta\), each term is a monomial in the \(\xi_s\) with nonnegative integer coefficient, and nothing cancels, so \(\deg f_{x,y,z}=\max_\zeta\deg f_\zeta\).
2. **bc-expressions**: §1–2 use the braid-connected expressions of Shi 2015 (reduced expressions in complete graphs) to describe “how adjacent factors that are close to a full braid relation are connected”. Lemma 2.2 gives: if \(z=x\cdot w_I\cdot y\) (\(|I|=2\)), then \(L(z)=L(x\cdot w_I)\) and \(R(z)=R(w_I\cdot y)\).
3. **Lemma 2.5 (complete classification of the failures of the dihedral sandwich)**: let \(z\in W_I\), \(I=\{s,t\}\), \(2<m_{st}<\infty\), \(\ell(z)\ge 2\), \(R(x'),L(y')\subseteq S\setminus I\). Then \(\ell(x'zy')<\ell(x')+\ell(z)+\ell(y')\) if and only if \(z=st\) (or \(ts\)), and \(x'\) ends, respectively \(y'\) begins, with a specific alternating segment involving a third generator \(t'\), where \(m_{st'},m_{tt'}<\infty\). In this case the length drops by exactly 2.
4. **Minimal-path argument** (§3.10): among the paths attaining the maximal degree, take one with \(\ell(x)\) minimal. One shows that the first step is a stay, which reduces to \(x=x'\cdot x_1\), \(y=y_1\cdot y'\) with dihedral elements \(x_1,y_1\in W_I\); since the dihedral part must attain its highest possible degree \(L(z_1)\), one can take \(x_1=y_1=w_I\). If this is not one of the exceptional cases of Lemma 2.5, then \(\deg=L(z_1)\le L(w_I)\); if it is, then \(\deg=L(st)+L(t')\le\max\{L(w_{s,t}),L(w_{s,t'}),L(w_{t,t'})\}\), and this step uses that all three pairs have labels \(\ge 3\).

The key point is that the budget is the true sum of weights \(\sum L(s)\), not “number of stays \(\times L_m\)”.

## Evidence and scope

### Scope

Complete graphs, arbitrary positive weights, \(b'(W)<\infty\). §3.11 further gives the shape of \(x,y,z\) when the maximal degree is attained.

### Why it does not carry over directly to Example 5.3

- The whole proof depends on “there are no commuting edges”: the theory of bc-expressions is designed for complete graphs, and both the classification of Lemma 2.5 and the final inequality of §3.10 use that all relevant labels are \(\ge 3\). Example 5.3 has \(m_{13}=m_{14}=m_{34}=2\), and commutation lets braid factors pass through each other and be rearranged.
- One of the largest spherical blocks of Example 5.3 is the rank-3 \(A_3\), not a dihedral group, which lies outside the budget framework of “charging into one dihedral \(w_I\)”.
- What carries over is the framework: a minimal path of highest degree, charging the weights of the stays into the longest element of one spherical block, and a weighted budget given by \(L(w_I)\). What has to be added are state variables and local lemmas that handle the \(A_3\) core and the commuting letters (library note).

## Role in the problem

- It is the source of the weighted optimal bound on the class of complete graphs, and together with Xi 2012 it covers the rows “without 2-edges” in the statistics of LeanProver's rank-4 tail ([[literature-coverage]]).
- Its path expansion keeps the order of the stays, which is finer than Chen–Hu's “unordered intersecting walls”. The idea behind LeanProver's finite-state certificate is the same ([[example-5-3-certificate]]).

## Sources

- Shi–Yang 2016, abstract, §1.1–1.5, Lemmas 2.2–2.5, Theorem 3.2, formula (3.2.1), Lemma 3.4, formulas (3.5.1)–(3.5.3), Lemmas 3.6–3.9, §3.10–3.11.
- Chen–Hu v10 §1.1, item (6) of the known cases.
- Library note `shi-yang-2016-weighted-complete.md`; project report `historical-optimal-bounds.md`.
