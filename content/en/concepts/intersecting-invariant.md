## Definition

By [[chen-hu-thm-1-5]],

\[
N'(W):=\max\{|\mathfrak{Q}|:\ \mathfrak{Q}\subseteq\mathfrak{P}\ \text{is an intersecting set}\}
\]

is finite (the set is nonempty, because \(\varnothing\) is an intersecting set). For a positive weight function \(L\), let \(L_m:=\max_{s\in S}L(s)\) and define

\[
N'_L(W):=N'(W)\,L_m .
\]

\(N'(W)\) depends only on \((W,S)\); the weight function enters only through \(L_m\). For equal parameters, \(N'_\ell(W)=N'(W)\).

### Comparison with \(N(W)\) and \(N_L(W)\)

- **\(N'(W)\ge N(W)\).** The reason given in §5 of the paper: \(N'(W)\) is an upper bound of the a-function, and every upper bound of the a-function is \(\ge N(W)\). One can also see it directly: for a spherical \(I\), the \(\ell(w_I)\) walls of \(W_I\) all contain the face \(C_I\) and form an intersecting set.
- **\(N'_L(W)\ge N_L(W)\).** Because \(L(w_I)\le\ell(w_I)\,L_m\le N(W)\,L_m\le N'_L(W)\).
- **The inequality can be strict.** In [[example-5-3]], \(N'(W)\ge7>6=N(W)\).

## Intuition

\(N'(W)\) is “the largest number of walls that intersect pairwise inside the Tits cone”, i.e. the size of a largest clique in the intersection graph of the root hyperplanes. It treats all intersecting sets alike: it does not ask whether they can come from deletion sequences, and it ignores the weights of the individual walls. These two coarsenings are exactly why \(N'_L(W)\) can be larger than \(N_L(W)\).

## Examples

- **Finite \(W\).** \(N'(W)=|\Phi^+|=\ell(w_0)=N(W)\).
- **\(I_2(m)\), \(m\) even, \(L(s)=a\), \(L(t)=b\).** \(N_L(W)=L(w_0)=\tfrac m2(a+b)\), whereas \(N'_L(W)=m\cdot\max(a,b)\). When \(a\neq b\) the latter is strictly larger. So even when \(N'(W)=N(W)\), for unequal parameters \(N'_L(W)\) is in general not the optimal bound. This also explains why Remark 5.2 of the paper needs a “more detailed verification”.
- **Infinite dihedral.** \(N'(W)=1=N(W)\).
- **Affine type, hyperbolic type of rank 3 (equal parameters).** \(N'(W)=N(W)\) ([[chen-hu-special-cases]]).
- **Example 5.3.** \(N'(W)\ge7>6=N(W)\); the paper does not give the exact value.

## Role in the problem

The explicit bound in Theorem 1.3 is exactly \(N'_L(W)\). It moves the boundedness problem entirely from the Hecke algebra to the geometry of the root system. To get from the Chen–Hu method to [[lusztig-conjecture-13-4]], one would need to replace \(N'_L(W)\) by a finer quantity, for example by counting only the realizable intersecting sets, or by weighting the walls ([[open-directions]]).

## Common pitfalls

- **\(N'_L(W)\) and \(N_L(W)\) are different.** The former is the bound proved by Chen–Hu, the latter is the bound of Lusztig's conjecture ([[nlw-candidate]]). Always \(N'_L(W)\ge N_L(W)\), and in general they are not equal.
- **\(N'(W)>N(W)\) is not a counterexample to the conjecture.** It only shows that this upper bound is not fine enough.
- **\(N'(W)\) is not “the maximal number of deletions that actually occur”.** The latter can be smaller, as happens in Example 5.3 ([[example-5-3-certificate]]).

## Sources

- Chen–Hu v10 §1.2: the definitions of \(N'(W)\), \(L_m\), and \(N'_L(W)=N'(W)L_m\).
- Chen–Hu v10 the beginning of §5 (\(N'(W)\ge N(W)\)), Example 5.3, Remark 5.2.
- Project report conjectures-and-next-questions.md §1–2.
