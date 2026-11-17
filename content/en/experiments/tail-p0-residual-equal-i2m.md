## Question

In the 504 rows of P0, the target \(I_2(M)\) competes with another \(I_2(M)\) of equal length. Can one prove that their shortest cone representatives never coincide, i.e. that no duplicate representative with the same right descent set occurs?

## Method

1. **Pairing witnesses**: for each row, find the paired equal-length \(I_2(M)\) target incidence in the same template, and check its uniqueness and that the target vertices do not overlap.
2. **Target-level right-descent separation**: check that the right-descent schemas ([[descent-set]]) of the source target and of the paired target differ.
3. **Cone checks at finite \(M\)**: run the cone checker on all 252 templates at \(M=17,25,40\), confirming that each of the two paired targets has a unique cone representative. A one-off trial run of 8 templates × 3 came first (24 cases, 0 failures); it turned out that this script overwrote the same output each time, so it was rewritten as a resumable runner that appends to JSONL.

## Scale and parameters

504 rows / 252 templates; 756 cases in the finite checks. 2026-09-07 03:53–04:21.

## Result

- 504/504 rows have a unique pairing witness; the overlap of target vertices is 0 throughout;
- 504/504 rows have target-level right-descent separation;
- 756/756 cone checks, 0 failures (`full_smoke_complete = true`, `closed = false`).

## Conclusions and limitations

- What remains is the semantic bridge: if two states have the same cone language, then they have the same right descent set (“same cone preserves right descents”). With it, target-level right-descent separation implies separation in the cone language ([[cone-types]]). A natural-language argument for the bridge (a single letter belongs to the cone \(\iff\) it is not a right descent) has been written, and Lean proves the implication “bridge ⇒ row separation”, but the bridge itself has not yet been formalized for the concrete Brink–Howlett machines; see [[tail-proof-drafts]] and [[lean-tail-certificate-skeleton]].
- Checks at finite \(M\) are not a proof for all \(M\). Part P0 of [[tail-obligations]].

## Reproduction

```bash
cd project
python3 scripts/build_tail_residual_equal_I2M_pair_witnesses_all_outside_v2.py
python3 scripts/verify_tail_residual_equal_I2M_target_descent_separation_all_outside_v2.py
sage -python scripts/run_tail_residual_equal_I2M_cone_smoke_resumable_all_outside_v2.py --resume   # default: 252 templates × M=17,25,40
```

## Sources

- Main project `reports/large-label-tail-residual-equal-I2M-pair-witnesses-all-outside-v2.md`
- Main project `reports/large-label-tail-residual-equal-I2M-target-descent-separation-all-outside-v2.md`
- Main project `reports/large-label-tail-residual-equal-I2M-cone-smoke-all-outside-v2.md` (the one-off trial run) and `-cone-smoke-resumable-all-outside-v2.md`
- Main project `reports/large-label-tail-same-cone-preserves-right-descents-proof-target.md`
- Main project `progress.md`, section 2026-09-06 (the three entries on pair witnesses, target descent separation and the smoke test)
