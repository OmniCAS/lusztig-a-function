## Definition

Let \((W,S)\) be a Coxeter system and \(\ell\) its length function ([[length-reduced-word]]). A function \(L:W\to\mathbb{Z}\) is called a **weight function** if

\[
\ell(ww')=\ell(w)+\ell(w')\ \Longrightarrow\ L(ww')=L(w)+L(w').
\]

If moreover \(L(s)>0\) for all \(s\in S\), \(L\) is called a **positive weight function**, and \((W,S,L)\) a positively weighted Coxeter group. Chen–Hu take \(L:W\to\mathbb{N}\) with \(L(s)>0\) from the outset; Lusztig in general allows \(L(s)\le0\), but assumes \(L(s)>0\) from Chapter 13 on.

Basic facts (Lusztig §3.1):

- \(L\) is determined by its values on \(S\): if \(w=s_1\cdots s_q\) is reduced, then \(L(w)=\sum_i L(s_i)\);
- the values on \(S\) are subject to a single constraint: \(L(s)=L(s')\) whenever \(m_{ss'}\) is odd;
- \(L(w^{-1})=L(w)\).

**Equal parameters** (the split case) means \(L=\ell\). Write \(L_m=\max_{s\in S}L(s)\); finite rank guarantees that it exists.

## Intuition

\(L\) gives each generator a “weight”, and the weight of an element is the sum of the weights of the letters of any reduced word for it; by the Matsumoto–Tits theorem ([[matsumoto-theorem]]) this does not depend on the choice of reduced word, provided the two sides of each braid relation have equal weight. When \(m_{st}\) is odd, the two sides of the braid relation \(sts\cdots=tst\cdots\) contain different numbers of \(s\) and \(t\), which forces \(L(s)=L(t)\); when \(m_{st}\) is even or \(\infty\) there is no constraint. Equivalently: \(L\) takes the same value on generators in \(S\) that are conjugate to each other.

In the Hecke algebra, \(L(s)\) determines the degree of \(\xi_s=v^{L(s)}-v^{-L(s)}\), so one “deletion” of \(s\) contributes \(L(s)\) to the degree ([[deletion-expansion]]).

## Examples

- **A₂**: \(m_{st}=3\) is odd, so necessarily \(L(s)=L(t)\), and \(L\) is a positive integer multiple of \(\ell\).
- **I₂(4)** (B₂): \(L(s)=a,\ L(t)=b\) can be chosen freely; \(w_0=stst\), \(L(w_0)=2a+2b\). In general, for even \(m\), \(L(w_0)=\tfrac m2(a+b)\).
- **Ã₁**: \(L(s)=a,\ L(t)=b\) arbitrary. The only spherical subsets are \(\varnothing,\{s\},\{t\}\), so \(N_L(W)=\max\{a,b\}\); Lusztig §13.4 shows with an explicit formula that it is indeed a bound.
- **Example 5.3**: the label 3 between \(s_2\) and \(s_3,s_4\) forces \(L(s_2)=L(s_3)=L(s_4)=b\); the label between \(s_1\) and \(s_2\) is 6, so \(L(s_1)=a\) is free. Hence \(N_L(W)=\max\{3a+3b,\ 6b\}\) (project report `lusztig-strong-conjecture.md` §12).

## Role in the problem

- It defines the weighted [[hecke-algebra]] and the candidate bound \(N_L(W)=\max_I L(w_I)\) ([[nlw-candidate]]).
- Chen–Hu's Theorems 1.4 and 1.5 do not involve \(L\) at all; \(L\) appears only in the last step, through the crude estimate \(\deg\xi_I\le pL_m\), which gives the bound \(N'(W)L_m\).
- The strong conjecture needs the actual weight sum \(\sum_n L(s_{i_n})\le N_L(W)\), not \(pL_m\); this is one of the reasons why unequal parameters are harder than equal parameters.

## Common pitfalls

- \(L\) cannot take arbitrary values on \(S\) (the constraint from odd labels).
- \(L(w)\) is not \(\ell(w)L_m\); estimating with \(L_m\) loses information.

## Sources

- Lusztig, *Hecke Algebras with Unequal Parameters* (2003), §3.1; §13.1 (from here on \(L(s)>0\) is assumed); §13.4 (the explicit formula for Ã₁).
- Chen–Hu, arXiv:2503.06432v10, §1.1 (positive weight functions), §1.2 (\(L_m\) and \(N'_L(W)=N'(W)L_m\)).
- Project reports `definitions-and-theorems.md` Definition 3; `lusztig-strong-conjecture.md` §3, §12.
