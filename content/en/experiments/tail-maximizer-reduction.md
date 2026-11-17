## Question

For rank 4 with largest finite label \(M\ge17\) (the other edges may take any labels or \(\infty\)), what shapes can the proper spherical subsets attaining [[nlw-candidate|\(N(W)\)]] have?

## Method

A pure length comparison of finite types ([[finite-coxeter-classification]], [[spherical-subset]]), rechecked item by item by a script:

- the longest elements of the irreducible finite types of rank 3 have length at most 15 (\(H_3\)), strictly less than \(M\) for \(M\ge17\);
- the longest element of the reducible finite type \(A_1\times I_2(m)\) of rank 3 has length \(m+1\);
- so the only spherical triples of rank 3 with length \(\ge M\) are \((2,2,M-1)\) (\(A_1\times I_2(M-1)\), length \(M\)) and \((2,2,M)\) (\(A_1\times I_2(M)\), length \(M+1\)).

## Scale and parameters

A combinatorial argument with an enumerative recheck; no cone types are involved.

## Result

Given at least one \(M\)-edge:

1. if some \(M\)-edge has an outside vertex commuting with both of its ends, then there is a proper parabolic subgroup of type \(A_1\times I_2(M)\), \(N(W)=M+1\), and the maximizers all have the form \(A_1\times I_2(M)\);
2. otherwise \(N(W)=M\), and the maximizers are the [[dihedral-coxeter-i2m|\(I_2(M)\)]] edges; they may be tied with \(A_1\times I_2(M-1)\), which is then a maximizer too.

So what remains for the tail are three families of cone-gate uniqueness problems with parameter \(M\): \(I_2(M)\); \(A_1\times I_2(M)\); \(I_2(M)\) tied with \(A_1\times I_2(M-1)\).

## Conclusions and limitations

- This is the basic reduction of [[large-label-tail]]; it supersedes [[tail-template-classification-m16]] and explains the exceptions in [[tail-max-edge-containment-refuted]].
- The reduction only settles “which subsets need to be checked”, not gate uniqueness itself; the latter is the object of all the later certificate engineering ([[tail-symbolic-certificate-v2]] and others).

## Reproduction

```bash
cd project
python3 scripts/analyze_rank4_large_label_maximizers.py
```

## Sources

- Main project `reports/large-label-tail-maximizer-reduction.md`
- Main project `playground/large-label-tail-maximizer-reduction.json`
- Main project `reports/large-label-tail-parameter-proof-draft.md` §1
- Main project `progress.md` 2026-09-06 (“wrote and ran scripts/analyze_rank4_large_label_maximizers.py”)
