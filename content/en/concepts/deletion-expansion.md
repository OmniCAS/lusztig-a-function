## Content

Fix \(x,y\in W\) and a reduced expression \(y=s_1s_2\cdots s_k\) of \(y\). Compute

\[
T_xT_y=T_x\,T_{s_1}T_{s_2}\cdots T_{s_k}
\]

by multiplying on the right by the \(T_{s_j}\) one at a time, from left to right. At each step the current state is a sum of terms “coefficient \(\times\) standard basis element \(T_u\)”; each term is treated with the letter \(s=s_j\) according to the [[hecke-multiplication-rule]]:

- if \(us>u\) (length-increasing): there is only one branch, \(u\to us\), with unchanged coefficient — the letter \(s_j\) is **kept**;
- if \(us<u\) (length-decreasing): the computation branches in two — **keep**: \(u\to us\), with unchanged coefficient; **delete** (also called stay): \(u\to u\), with the coefficient multiplied by \(\xi_{s_j}=v^{L(s_j)}-v^{-L(s_j)}\).

Write the set of deleted positions as \(I=\{i_1<\cdots<i_p\}\) and set

\[
z_I=x\,s_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_p}}\cdots s_k,\qquad \xi_I=\prod_{n=1}^{p}\xi_{s_{i_n}} .
\]

Induction on \(k\) gives Chen–Hu's equation (1.2):

\[
T_xT_y=\sum_I\xi_I\,T_{z_I},
\]

where \(I\) runs over the sequences satisfying the **descent condition** (1.3): for each \(n=1,\dots,p\), the current element at the moment the \(i_n\)-th letter is deleted, \(u_n=x\,s_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_{n-1}}}\cdots s_{i_n-1}\), satisfies \(u_ns_{i_n}<u_n\).

Three immediate consequences:

1. **Positivity**: \(f_{x,y,z}=\sum_{I:\,z_I=z}\xi_I\) is a polynomial in the \(\xi_s\) with nonnegative integer coefficients ([[structure-constants-f]]).
2. **Degree formula**: \(\deg_v\xi_I=\sum_nL(s_{i_n})=:\operatorname{wt}(I)\), with leading coefficient \(+1\). The leading terms of different \(I\) do not cancel, so
\[
\deg_v f_{x,y,z}=\max\{\operatorname{wt}(I) : I\ \text{allowed},\ z_I=z\}.
\]
3. **Crude estimate**: \(\operatorname{wt}(I)\le pL_m\). For equal parameters the degree is exactly the maximal number of deletions \(p\).

## Intuition

Think of the reduced word of \(y\) as a sequence of instructions. When, at some step, an instruction “goes back” (decreases the length), you may follow it, or **skip it** and pay a factor \(\xi_s\). The final \(T_z\) is the result of “executing the instructions that were not skipped”, and the degree is the sum of the weights of the skipped letters. So the boundedness problem becomes a purely combinatorial problem: **how large can the total weight of the letters that can legitimately be skipped be?**

The difficulty is that the descent condition is **dynamic**: whether a position can be deleted depends on which letters were deleted before it, not on the original prefix \(xs_1\cdots s_{i-1}\). The examples below show this.

## Examples

A₂, equal parameters, \(\xi=v-v^{-1}\).

**(1) \(T_sT_s\)**: \(x=s\), \(y=s\). \(s\cdot s=e<s\), so the computation branches: keeping gives \(T_e\), deleting gives \(\xi T_s\). So \(T_sT_s=T_e+\xi T_s\).

**(2) \(T_{sts}T_s\)**: \(sts\cdot s=st<sts\), branching: \(T_{sts}T_s=T_{st}+\xi\,T_{sts}\).

**(3) \(T_{st}T_{ts}\)**: \(x=st\), \(y=ts\), \(s_1=t\), \(s_2=s\).

- Step 1 (letter \(t\)): \(st\cdot t=s<st\), branching into \(\{s:1\}\) (keep) and \(\{st:\xi\}\) (delete position 1).
- Step 2 (letter \(s\)):
  - from \(s\): \(s\cdot s=e<s\), branching into \(\{e:1\}\) (keep) and \(\{s:\xi\}\) (delete position 2);
  - from \(st\): \(st\cdot s=sts>st\), length-increasing, so only keeping is possible, giving \(\{sts:\xi\}\).

Altogether

\[
T_{st}T_{ts}=T_e+\xi\,T_s+\xi\,T_{sts},
\]

where the three terms correspond to \(I=\varnothing\), \(I=\{2\}\) and \(I=\{1\}\). Note that \(I=\{1,2\}\) is **not allowed**: position 2 can be deleted on its own, but after deleting position 1 the current element is \(st\), and \(st\cdot s\) is length-increasing. This is the dynamic nature of the descent condition. The maximal number of deletions is 1, while \(\ell(y)=2\).

```widget folds
group: A2
mode: chenhu
x: st
y: ts
path: F
all: true
caption: Figure: Chen–Hu's picture, in which the state \(u\) is the chamber \(uC\) and multiplying on the right by a letter crosses one of its walls. It starts just after deleting position 1: at the current element \(st\) the wall of the letter \(s\) faces away from \(C\), so the letter must be kept, which is why \(I=\{1,2\}\) is not allowed. Below are all three paths and the three terms above.
```

**(4)** The same method shows that the coefficient of \(T_{sts}\) in \(T_{sts}T_{sts}\) is \(\xi^3+\xi\): \(\xi^3\) comes from deleting at all three steps, and \(\xi\) from “keep, delete, keep” (see [[longest-element-square]]).

## Role in the problem

Tang's proof of the sharp bound uses its left-multiplication mirror: multiplying on the left along a reduced word of \(a\), a “deletion” becomes a “fold” ([[fold-paths]]).

This is the starting point of Chen–Hu's proof (§1.2): by the degree formula, it suffices to prove that the lengths \(p\) of all allowed deletion sequences have a uniform upper bound. Theorem 1.4 sends each deletion sequence satisfying (1.3) to an intersecting set of size \(p\) ([[chen-hu-thm-1-4]]), and Theorem 1.5 says that the sizes of intersecting sets are bounded; together they give the bound \(N'(W)L_m\). Geometrically, the \(n\)-th deletion corresponds to the wall \(H_n\) crossed at step \(i_n\) by the gallery \(xC\to\cdots\to xyC\), and condition (1.3) is equivalent to the separation relation of Lemma 2.15 ([[deletion-sequence]], [[chamber-path]]). Appendix A writes \(z_I\) as \(xt_{i_1}\cdots t_{i_p}y\), where \(t_i=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\), and (1.3) becomes an increasing path in the Bruhat order ([[appendix-a-bruhat-paths]]); Appendix B proceeds by induction on \(\ell(y)\) and tracks each term \(f_zT_z\) directly.

LeanProver's work on the strong conjecture is also based on it: Lusztig's conjecture is equivalent to “every allowed deletion sequence satisfies \(\operatorname{wt}(I)\le N_L(W)\)” (`lusztig-strong-conjecture.md` §6), and both the exact verifier and the finite-state certificates track only the deletion branches ([[exact-verifier]]).

## Common pitfalls

- “Deleting” means staying in place and multiplying by \(\xi_s\), not moving one step down; the branch that moves down is the “keep” branch.
- The descent condition looks at the current element (with the earlier letters already deleted), not at the original prefix.
- The same \(z\) can be reached by several paths, whose coefficients add up and never cancel; but different paths may have different top degrees, and the degree is the maximum.
- The allowed \(I\) depend on the chosen reduced expression, but the resulting \(f_{x,y,z}\) do not.

## Sources

- Chen–Hu, arXiv:2503.06432v10, §1.2, equation (1.2) (the expansion) and equation (1.3) (the descent condition); Appendix A (the rewriting with Bruhat paths); the beginning of Appendix B (\(f_z\) as a polynomial in the \(\xi_s\)).
- Lusztig 2003, §3.2; the proof of Lemma 10.4 uses the same letter-by-letter expansion.
- Project reports `proof-strategy.md` §1; `lusztig-strong-conjecture.md` §6.
