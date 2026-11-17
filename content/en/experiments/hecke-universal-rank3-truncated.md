## Question

Inside a finite length box of an infinite Coxeter group, do structure constants of degree greater than \(N_L(W)\) occur? The run also tests the verifier's modes for unequal parameters and for truncation.

## Method

The same verifier ([[exact-verifier]]), with the universal rank-3 matrix (three \(\infty\) edges) and \(L=(1,2,3)\) as input. All parabolic subgroups on two generators are infinite, so \(N_L(W)=\max\{1,2,3\}=3\). The verifier also records the largest degree that the box can reach according to [[naive-degree-bound]], to judge whether the search is able to go beyond the conjectured bound at all.

## Scale and parameters

- Truncation \(\ell(x)\le6,\ \ell(y)\le6\); all products and all resulting terms \(z\) are enumerated.
- 36,100 products, 58,177 nonzero structure constants; about 79 seconds (SageMath 10.9).
- `input_degree_ceiling = 15`, `can_test_degree_above_bound = true`.

## Result

The observed largest degree is 3, equal to \(N_L(W)\); no counterexample was found.

## Conclusions and limitations

- This is a nontrivial counterexample search inside a finite box; it can only say “no counterexample in this box”, and is not a proof.
- The conjecture for universal Coxeter groups already has a theoretical proof; this example mainly tests the implementation of unequal parameters and truncation, and gives no new mathematical information.

## Reproduction

```bash
cd research
sage -python sagecode/lusztig_bound_verifier.py \
  --matrix-json '[[1,"inf","inf"],["inf",1,"inf"],["inf","inf",1]]' \
  --weights 1,2,3 --x-max-length 6 --y-max-length 6
```

## Sources

- Research repository `reports/computational-verification.md` §4, §6
- Research repository `reports/verification-results.json` (the case “Universal rank 3, unequal parameters, truncated”)
- Research repository `sagecode/README.md`, “One infinite group”
