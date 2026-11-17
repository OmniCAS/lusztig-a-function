## Statement

**Lusztig 2020 Problem (b)** (arXiv:2006.08535 §2). Let \(I\) be a finite set, \((m_{ij})\) a Coxeter matrix, \(W\) the corresponding Coxeter group, and \(L\) a weight function with \(L(w)>0\) (\(w\ne 1\)) that is additive whenever lengths add. The problem is:

> Show that there exists an integer \(N\ge 0\) such that \(v^{-N}f_{x,y,z}\in\mathbb Z[v^{-1}]\) for all \(x,y,z\in W\).

Lusztig notes: see [L03, 13.4]; this is obvious when \(W\) is finite, and known when \(W\) is an affine Weyl group.

**Chen–Hu v10 Remark 1.2**: in this short paper Lusztig also conjectures that a bound exists, but does not specify the explicit bound \(N_L(W)\).

**Answer**: [[chen-hu-main-theorem|Chen–Hu Theorem 1.3]] proves that every positively weighted Coxeter group of finite rank has the bound \(N'_L(W)=N'(W)\cdot L_m\), and thereby answers Problem (b) in the affirmative.

## Intuition

Problem (b) asks only about [[boundedness-property|boundedness]] itself, not about what the bound is. It is much weaker than [[lusztig-conjecture-13-4]], yet already enough to support a lot of theory: in the same paragraph Lusztig goes on to say that, assuming (b), one can define [[a-function|\(a(z)\)]] for each \(z\) together with the leading coefficients \(\gamma_{x,y,z^{-1}}\), and hence write down the multiplication of [[asymptotic-ring-j|\(J\)]]; he then poses Problem (c): show that it is associative.

## Evidence and scope

- Finite and affine types have long been known to be bounded (Lusztig 2003 Lemma 13.3; Lusztig 1985 Theorem 7.2).
- For general finite rank, Chen–Hu's proof gives an explicit but extremely crude estimate: \(N'(W)<R(|S|+2;m)\), where \(R\) is a multicolour Ramsey number and \(m\) is the number of root inner products \(B(\alpha,\beta)\in(-1,1)\) that can occur (end of v10 §4); see [[chen-hu-thm-1-5]].
- Example: in Example 5.3 with equal parameters, the bound given by Chen–Hu satisfies \(N'(W)\ge 7\); the optimal value 6 comes from a LeanProver certificate ([[example-5-3-certificate]]), not from the paper.

## Role in the problem

- This is the problem that Chen–Hu actually solved. Its consequences: the \(a\)-function is bounded; the theory that presupposes boundedness (the premise of P1–P15, the definition of \(J\), the existence of the lowest two-sided cell for equal parameters) now has a foundation for all systems of finite rank. See [[lusztig-p1-p15]], [[lowest-two-sided-cell]].
- Its separation from Conjecture 13.4 is exactly the difference between Level B and Level C in the [[bound-hierarchy]].

## Common pitfalls

- “Problem (b) is solved” does not mean “Conjecture 13.4 is solved”. The former is about existence; the latter specifies a concrete optimal bound.
- The setting of Problem (b) itself requires \(I\) (i.e. \(S\)) to be finite.
- Lusztig lists it as an open problem with “Show that …”; Chen–Hu Remark 1.2 call it a conjecture. Both refer to the same statement.

## Sources

- Lusztig 2020, *Open problems on Iwahori–Hecke algebras*, arXiv:2006.08535, §2 Problems (b)(c).
- Chen–Hu v10 Remark 1.2, Theorem 1.3, end of §4 (\(|\mathfrak Q|<R(\dim V+2;m)\)).
- Project report `paper-overview.md` §7.
