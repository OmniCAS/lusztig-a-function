## Statement

**Li–Shi 2019, *The boundedness of a weighted Coxeter group with non-3-edge-labeling graph*, J. Algebra Appl. 18, 1950085, Theorem 6.2.**

- **Assumptions**: \(L\) is an arbitrary positive weight function; \(m_{st}\ne 3\) for all \(s,t\in S\); and (in the abstract) \(N(W):=\max\{L(w_I):\ |W_I|<\infty\}<\infty\). \(S\) need not be finite. The \(N(W)\) of the paper is the \(N_L(W)\) of this site.
- **Conclusion**: \(N_L(W)\) is a bound, i.e. \(\deg f_{x,y,z}\le N_L(W)\) for all \(x,y,z\); this verifies [[lusztig-conjecture-13-4]] on this class of graphs.

## Intuition

**Why removing the label 3 brings rigidity.** If \(m_{st},m_{tr}\ge 4\), then \(W_{\{s,t,r\}}\) is infinite (§1.6(6), by the classification of finite types). So without 3-edges, the only irreducible finite parabolic subgroups are single vertices and dihedral groups with \(4\le m<\infty\) (§3.1). Every finite spherical support splits into orthogonal “singles” and “couples” (Definition 3.2), and blocks like \(A_3\), joined by two 3-edges, cannot occur.

**Skeleton of the proof.**

1. **Path expansion and reduction** (Lemma 2.1, taken from Shi–Yang): \(\deg f_{x,y,z}\) equals the maximum of the stay weights of a single path. Proposition 2.6 reduces \(\delta(z):=\max_{x,y}\deg f_{x,y,z}\) to some **admissible triple** \(\Gamma=(x,w,y)\): \(W_{N(w)}\) is finite (\(N(w)\) is the support of \(w\)), the descents on the right of \(x\) and on the left of \(y\) each generate an infinite group together with \(N(w)\) (Definition 2.3), and \(\delta(z)=L(w)+\deg f_{x,wy,z}\).
2. **Catalogue of mismatches** (Theorem 3.5): for an admissible triple, \(xwy\ne x\cdot w\cdot y\) if and only if one of ten local shapes (a)–(j) occurs. Each shape involves only a short chain, such as \((r\text{—}t\text{—}s)\), \((s\text{—}t\text{—}r\text{—}v)\), \((s\text{—}t\text{—}r\text{—}v\text{—}u)\), or a cycle \((r\text{—}t\text{—}s\text{—}r)\). The notation \((s_1\text{—}\cdots\text{—}s_n)\) means that the relevant labels are all finite and are \(\ge 4\) exactly between neighbours.
3. **Budget**: the set of generators that fall into (a)–(j) is denoted \(N(\Gamma)\) and given weights \(T_\Gamma\) (Definition 4.1), organized into maximal chains or cycles (Definition 4.3). Lemma 6.1 gives \(\max_z\deg f_{x,wy,z}\le\sum_{f\in N(\Gamma)}T_\Gamma(f)\); Lemma 4.6(2) and Lemma 2.11 (the weights on a chain or cycle with labels \(\ge 4\) can be charged into some finite \(w_U\)) give \(L(w)+\sum T_\Gamma\le L(w_I)\le N_L(W)\).
4. **Local lemmas**: Lemmas 2.7–2.9 are forbidden-prefix lemmas that depend only on the labels among three or four generators, see [[forbidden-prefix-lemmas]]; Lemma 2.10 describes the structure of the first collision when “each side is additive but the whole is not”.

## Evidence and scope

### Scope

Arbitrary positive weights, all \(m_{st}\ne 3\), \(N_L(W)<\infty\). Besides the finite, affine and hyperbolic graphs without 3-edges listed in §0 of the paper, this also includes types such as universal (all \(\infty\)) and right-angled (\(m\in\{2,\infty\}\)).

### Why it does not carry over directly to Example 5.3

- Example 5.3 has \(m_{23}=m_{24}=3\), which is exactly what the core assumption excludes. One of its largest spherical blocks, \(W_{\{s_2,s_3,s_4\}}\cong A_3\), cannot be split into an orthogonal product of singles and couples, so the dichotomy of Definition 3.2 fails.
- The catalogue (a)–(j) of Theorem 3.5 is exhaustive under the premise “irreducible spherical blocks have rank \(\le 2\) and labels \(\ge 4\)”, and is incomplete for systems containing \(A_3\); the chain budget of Lemma 2.11 handles only chains with labels \(\ge 4\).
- Of the five earlier papers, this one is closest to the target of Example 5.3: it works directly with the weighted standard basis, formulates the sandwich mismatch in terms of admissible triples, and gives a catalogue of local bad shapes that can be turned into a program. The most concrete gap is to extend the single/couple catalogue to allow one \(A_3\) component while keeping the recursive budget \(\le 6\) (project report `historical-optimal-bounds.md`).

## Role in the problem

- It covers the rows “without 3-edges” in the statistics of LeanProver's rank-4 tail ([[literature-coverage]]).
- Theorem 3.5 studies exactly “each side additive, the whole not”, which is almost isomorphic to the [[sandwich-necessary|sandwich statement]].
- Lemma 2.7 is used to block one kind of first-step cancellation in the large-label tail (main project `progress.md` 2026-10-15).

## Common pitfalls

- “No label 3” is not the technically accidental exclusion of one number: every irreducible finite type of rank \(\ge 3\) (\(A_n,B_n,D_n,E_{6,7,8},F_4,H_3,H_4\)) contains the label 3, so this condition excludes exactly all irreducible finite blocks of rank \(\ge 3\), and that is why the classification can be closed.
- Lemma 2.10 is not a forbidden-prefix lemma; it holds in every Coxeter group and needs no condition on the labels.

## Sources

- Li–Shi 2019, abstract, §0, §1.3–1.6, Lemmas 2.1–2.11, Definition 2.3, Proposition 2.6, §3.1, Definition 3.2, Theorem 3.5, Corollary 3.16, Definitions 4.1, 4.3, Lemma 6.1, Theorem 6.2.
- Chen–Hu v10 §1.1, item (7) of the known cases.
- Library note `li-shi-2019-no-three.md`; project report `historical-optimal-bounds.md`; main project `progress.md` 2026-10-15.
