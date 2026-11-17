## Question

In the strict-gap rows of P1, all outside competitors are shorter than the target, but this does not yet exclude duplicate cone representatives. At least at finite \(M\), do all these templates satisfy gate uniqueness?

## Method

1. Coverage index: fold the 6,186 strict-gap rows into template / target buckets.
2. Cone checks at finite \(M\): run the cone checker ([[cone-type-automaton]]) on each template at \(M=17,25,40\); the results are appended to JSONL, so the run can be resumed in batches.
3. Connectivity analysis: some templates are disconnected direct products for concrete \(M\) and have no proper maximizer to check; this “direct product / vacuously true” case is checked separately.

## Scale and parameters

- 6,186 rows / 6,015 templates (sources: the original strict gap 2,833 + 3,353 promoted; 6,115 rows with gap = 1, 71 rows with gap = 2).
- 18,045 cases (6,015 × 3); largest elementary / cone states 469.
- Disconnected: 17 templates / 19 rows, with 51 additional cases.
- 2026-09-07 04:28–07:56.

## Result

- 18,045/18,045 completed: 18,039 decided, 6 with no proper maximizer (all disconnected direct products), 0 non-vacuous failures.
- The 51 disconnected cases: 45 decided, 6 with no proper maximizer, 0 failures; `direct_product_reduction_closed = true`.
- After the direct products are separated out, the connected hard core of P1 is 6,167 rows / 5,998 templates.

## Conclusions and limitations

- Evidence at finite \(M\); `closed = false`. Excluding cone duplicates in the connected hard core still needs an argument for all \(M\); for the later structural analysis see [[tail-p1-structure-audits]] and [[tail-p1-transition-fingerprints]]. Part P1 of [[tail-obligations]].

## Reproduction

```bash
cd project
python3 scripts/build_tail_p1_strict_gap_coverage_index_all_outside_v2.py
sage -python scripts/run_tail_p1_strict_gap_cone_smoke_resumable_all_outside_v2.py \
  --offset-templates 0 --limit-templates 40          # advance the offset batch by batch up to 6,015
sage -python scripts/verify_tail_p1_disconnected_direct_product_vacuous_all_outside_v2.py
```

## Sources

- Main project `reports/large-label-tail-p1-strict-gap-coverage-index-all-outside-v2.md`
- Main project `reports/large-label-tail-p1-strict-gap-cone-smoke-resumable-all-outside-v2.md` and the corresponding summary JSON
- Main project `reports/large-label-tail-p1-strict-gap-connectivity-all-outside-v2.md`, `-p1-disconnected-direct-product-vacuous-all-outside-v2.md`
- Main project `progress.md`, section 2026-09-06 (the three entries on the P1 coverage index, the P1 smoke test and the disconnected case)
