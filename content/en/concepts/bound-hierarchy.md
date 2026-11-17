## Definition

Fix a positively weighted Coxeter system \((W,S,L)\) of finite rank. The project report `lusztig-strong-conjecture.md` §2 distinguishes three statements:

- **Level A** (the \(a\)-function is bounded): \(\exists N\ \forall z\in W,\ a(z)\le N\). Without presupposing boundedness, \(a(z)\) is understood as \(\sup_{x,y}\deg h_{x,y,z}\in\mathbb N\cup\{\infty\}\), as in Lusztig 1985 §2.1.
- **Level B** (the standard basis has some uniform bound): \(\exists N\ \forall x,y,z,\ \deg f_{x,y,z}\le N\), i.e. \((W,S,L)\) is [[boundedness-property|bounded]].
- **Level C** (the specified bound): \(\forall x,y,z,\ \deg f_{x,y,z}\le N_L(W)\), i.e. [[lusztig-conjecture-13-4]].

Summarized in one number: let \(b(W):=\max_{x,y,z}\deg f_{x,y,z}\) (the smallest bound). It is known that

\[
N_L(W)\ \le\ b(W)\ \le\ N'_L(W)=N'(W)\cdot L_m ,
\]

where the left inequality is [[nlw-lower-bound]] and the right one is [[chen-hu-main-theorem|Chen–Hu Theorem 1.3]]. Level C is exactly \(b(W)=N_L(W)\).

## Intuition

The real dividing line lies between “some bound exists” and “the bound is \(N_L(W)\)”.

- **A and B are equivalent, with the same constant** ([[a-function-vs-degree]]): Lusztig 2003 Lemma 13.5 gives B ⇒ A; the same change of basis gives A ⇒ B (stated by Xi 2012 §1.4(a) and Zhou 2013 §1.2 for equal parameters, used by Shi–Yang 2016 in the weighted case). They are still worth writing separately: A is in the language of the KL basis and is the historical formulation (Xi 1994 Question 1.13(iv)); B is in the language of the standard basis and can be handled directly with the deletion expansion, and B is what Chen–Hu prove.
- **C is stronger than B**: besides existence it gives an explicit and optimal bound. Whether all systems satisfy C is not known. C also has an \(a\)-function version: \(\max_z a(z)=N_L(W)\).

| Level | Statement | Current status |
|---|---|---|
| A | \(a\) is uniformly bounded | Proved (follows from B) |
| B | A bound exists | Proved: Chen–Hu Theorem 1.3, with bound \(N'_L(W)\) |
| C | \(N_L(W)\) is a bound | Proved (Tang's preprint, verified by this site's Lean formalization); see [[sharp-bound-theorem|the sharp bound theorem]] |

## Examples

- **\(B_2\), \(L(s)=1\), \(L(t)=2\).** The finite group satisfies C: \(b(W)=N_L(W)=6\), whereas \(N'_L(W)=4\cdot 2=8\) (\(N'(W)=4\), Chen–Hu §5.1). Even in finite type, the explicit bound of Chen–Hu need not be optimal.
- **The infinite dihedral group.** \(N_L(W)=b(W)=\max(L_1,L_2)\) (Lusztig 2003 §13.4).
- **Example 5.3, equal parameters.** \(N(W)=6\), \(N'(W)\ge 7\) (Chen–Hu). LeanProver's certificate gives \(b(W)=6\), so C holds; this is a computer-assisted proof by LeanProver, not a result from the literature ([[example-5-3-certificate]]).

## Role in the problem

- It states precisely what Chen–Hu achieved: B (and hence A) holds for all systems of finite rank; C was then open in general, and was later proved by Tang's preprint and verified by this site's Lean formalization ([[lusztig-conjecture-13-4]]).
- From B to C there are two losses (`lusztig-strong-conjecture.md` §8): the realizable deletion sequences are relaxed to all [[intersecting-set|intersecting sets]] (\(N'(W)\) can be larger than \(N(W)\), see [[example-5-3]]); and the actual weight sum \(\sum_jL(s_{i_j})\) is relaxed to \(p\cdot L_m\). For further directions see [[open-directions]].

## Common pitfalls

- **\(N'_L(W)\) and \(N_L(W)\) must not be confused.** The former is the bound proved by Chen–Hu (Level B), obtained as the largest size of an intersecting set times the largest weight; the latter is the candidate bound of Conjecture 13.4 (Level C), obtained from the finite parabolic subgroups.
- Do not read A as a weaker statement than B: the two are equivalent.
- Chen–Hu do not prove C in any new case; the \(N'(W)=N(W)\) in the special cases (§5) recovers known results with their own method.

## Sources

- Project reports `lusztig-strong-conjecture.md` §2, §8, §12; `conjectures-and-next-questions.md` §1–§2.
- Lusztig 2003 (arXiv v2) Lemma 13.5, Conjecture 13.4, §13.4.
- Xi 2012 §1.4(a); Zhou 2013 §1.2; Shi–Yang 2016 equation (3.2.1).
- Chen–Hu v10 Theorem 1.3, Conjecture 1.1, §5.1, Example 5.3.
