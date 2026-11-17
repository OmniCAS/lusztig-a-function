## Question

Once the blueprints are definable on all connected rows of P1, can a “target-preserving” relabelling quotient by concrete edge labels compress the 6,167 rows into a small number of proof entry points?

## Method

For each connected row, take the target-preserving canonical raw edge pattern (keeping the concrete symbolic labels of both the target edges and the non-target edges), and count the quotient patterns.

## Scale and parameters

6,167 rows / 5,998 templates; 2026-09-07 05:35–05:37.

## Result

Compressed only to 6,103 quotient patterns (the shape–pattern pairs and the family–pattern pairs also number 6,103); even the most common pattern corresponds to only 2 rows. The reason is that many bounded non-target labels are pairwise distinct.

## Conclusions and limitations

- This quotient is too fine to serve as a set of proof entry points and was abandoned; on the same day it was replaced by the coarse interface quotient, which keeps only the information relevant to the target and the label categories (329 classes, see [[tail-p1-structure-audits]]).
- The artifacts passed their checks and are kept as a negative result. Part of the process record of P1 in [[tail-obligations]].

## Reproduction

```bash
cd project
python3 scripts/build_tail_p1_connected_pattern_quotient_all_outside_v2.py
```

## Sources

- Main project `reports/large-label-tail-p1-connected-pattern-quotient-all-outside-v2.md`
- Main project `playground/large-label-tail-p1-connected-pattern-quotient-all-outside-v2.json`
- Main project `progress.md`, section 2026-09-06 (“target-preserving canonical raw pattern quotient … compressed only to 6,103 quotient patterns”)
