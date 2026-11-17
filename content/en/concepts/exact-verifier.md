## Content

LeanProver's first tool is a SageMath program (research repository `sagecode/lusztig_bound_verifier.py`). For a given Coxeter matrix and weight function, it directly expands the standard basis products \(T_xT_y=\sum_z f_{x,y,z}T_z\) in the Hecke algebra (see [[structure-constants-f]]) and compares the largest observed degree \(\deg_v f_{x,y,z}\) with the candidate bound [[nlw-candidate|\(N_L(W)\)]].

The computation has two layers.

1. **Fast layer (dynamic programming on the top degree).** Fix a reduced expression \(y=s_1\cdots s_k\) of \(y\), start from \(T_x\) and multiply on the right by the \(T_{s_i}\) one at a time, branching according to the [[hecke-multiplication-rule]]: when the length increases there is only the “move” branch \(T_{ws_i}\), with unchanged degree; when the length decreases there is also the “stay” branch \((v^{L(s_i)}-v^{-L(s_i)})T_w\), which adds \(L(s_i)\) to the degree. For each intermediate element the program keeps only the largest degree with which it can be reached, together with one path realizing it.
2. **Exact layer.** For the \((x,y,z)\) attaining the maximum, \(f_{x,y,z}\in\mathbb Z[v,v^{-1}]\) is expanded again in full, and its degree is asserted to equal the value of the fast layer; the test suite also compares the two layers term by term for all 36 products of \(A_2\).

Keeping only the maximum is reliable because the leading \(v\)-coefficient of every branch factor is \(+1\), so when branches merge the top-degree terms do not cancel, and hence
\[
\deg_v f_{x,y,z}=\max\{\text{total weight of a deletion path reaching }z\}.
\]

The algorithm for \(N_L(W)\) enumerates all subsets \(I\) of \(S\), decides whether \(W_I\) is finite, and for the finite ones computes \(L(w_I)\) and takes the maximum. The input weights must satisfy “\(m_{st}\) odd \(\Rightarrow L(s)=L(t)\)”, otherwise they do not extend to a weight function, and the program rejects them.

For every run, the project must state which **verification category** it belongs to:

- **Exhaustive**: \(W\) is finite and all \(x,y\) are enumerated. This is a complete computational proof for that concrete input.
- **Truncated**: \(W\) is infinite and only the box \(\ell(x)\le d_x\), \(\ell(y)\le d_y\) is checked. A pass only allows saying “no counterexample was found in this box”.
- **Regression box**: by the [[naive-degree-bound]] \(\deg f_{x,y,z}\le\min\{L(x),L(y)\}\), if \(\min\{L(x),L(y)\}\le N_L(W)\) everywhere in the box, then this box cannot, a priori, exceed the conjectured bound. Such a run only checks that the implementation is correct and does not count as evidence about the conjecture. The field `counterexample_search_scope.can_test_degree_above_bound` of the output JSON records exactly this.

## Intuition

By the [[deletion-expansion]], Conjecture 13.4 is equivalent to a combinatorial statement: every allowed deletion path has weight at most \(N_L(W)\). So verification does not need to construct the Kazhdan–Lusztig basis; a max-plus dynamic programme on group elements suffices. The role of the exact layer is to prevent “tracking only the maximum” from hiding implementation errors.

Distinguishing the three categories is a writing discipline of the project: on an infinite group no finite box can yield an all-length conclusion, and a box only counts as a search if it is large enough to be able to exceed the bound.

## Evidence and scope

Baseline run of 2026-08-31 (SageMath 10.9):

| Input | Category | \(N_L(W)\) | Largest observed degree | Products checked |
|---|---|---:|---:|---:|
| \(A_2\), \(L=(1,1)\) | exhaustive | 3 | 3 | 36 |
| \(A_3\), \(L=(1,1,1)\) | exhaustive | 6 | 6 | 576 |
| \(B_3\), \(L=(1,1,2)\) | exhaustive | 12 | 12 | 2,304 |
| rank-3 universal, \(L=(1,2,3)\) | truncated \(\ell(x),\ell(y)\le6\) | 3 | 3 | 36,100 |
| Chen–Hu Example 5.3 | truncated \(\ell(x)\le6,\ \ell(y)\le8\) | 6 | 6 | 96,492 |

In total, 135,508 standard basis products and 317,687 nonzero structure constants were checked exactly.

An example that can be done by hand: in \(A_2\), with \(x=y=z=w_0=s_1s_2s_1\), the program gives
\[
f_{w_0,w_0,w_0}=-v^{-3}+2v^{-1}-2v+v^{3}=\xi^3+\xi,\qquad \xi=v-v^{-1},
\]
of degree \(3=N(W)\). The \(\xi^3\) comes from the path that stays at all three steps.

The Example 5.3 row only counts as a regression box: in the box \(\ell(x)\le6\), so a term of degree seven is excluded a priori by the trivial bound. The all-length conclusion for Example 5.3 comes from the later [[example-5-3-certificate]] and has nothing to do with this box.

## Role in the problem

It is the baseline for all later computations of the project: first confirm on finite types that the implementation is correct, then fix the wording “exhaustive / truncated / regression”. It also exposed the limits of brute force: Example 5.3 already has 3,350 elements of length \(\le 12\), and quadratic pairing quickly becomes infeasible. This led the project to finite-automaton certificates, including [[example-5-3-certificate]], [[sandwich-language-certificate]] and the scan of [[rank4-frontier]].

The program verifies the degree bound for the standard basis. By [[a-function-vs-degree]] this implies the bound for the \(a\)-function, but the program itself does not compute the \(a\)-function.

## Common pitfalls

- “Five cases pass, so the general conjecture holds” is wrong.
- “Example 5.3 passes up to length 8, so there is no term of degree seven” is also wrong, because that box has no capacity to exceed the bound.
- Verifying the degree bound for the standard basis is not the same as computing all of the \(a\)-function independently.

## Sources

- Research repository report `reports/computational-verification.md` (§1–§9)
- Research repository `sagecode/lusztig_bound_verifier.py`, `sagecode/run_examples.py`, `sagecode/README.md`, `reports/verification-results.json`
- Main project `memory.md`, sections “Evidence and wording” and “Computational baseline”
