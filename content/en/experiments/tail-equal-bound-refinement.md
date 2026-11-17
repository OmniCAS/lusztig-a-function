## Question

In [[tail-symbolic-certificate-v2]] there are 3,857 rows with “upper bound for the length of the outside competitors = \(M\) = length of the target”, which cannot be excluded by a length gap. Do these rows really have outside spherical competitors of equal length, or is the upper bound too conservative?

## Method

- For each row, enumerate all finite spherical outside parabolic competitors in the same rank-4 template and compute their actual longest lengths;
- use this to split the gap layer again into strict length differences and genuine equal lengths, and reverify the tightened length sublemma for the strict class.

## Scale and parameters

3,857 equal-bound rows; 6,690 rows in the gap layer. 2026-09-07 03:50–03:51.

## Result

- 3,353 rows only had a conservative upper bound and in fact have a strict length difference; 504 rows (252 templates) have a genuine [[dihedral-coxeter-i2m|\(I_2(M)\)]] competitor of equal length; there is no genuine equal-length competitor of type \(A_1\times I_2(M-1)\).
- The strict gap layer becomes 6,186 rows (the original 2,833 + 3,353 promoted), and the tightened length sublemma holds 6,186/6,186; the 504 rows (gap = 0) remain open and become P0.
- The first version wrongly required all 6,690 rows to be strict; it was stopped by the 504 failures with gap = 0 and then corrected.

## Conclusions and limitations

- This reduces the obligations that genuinely need “separation by right descent sets at equal length” from 3,857 rows to 504, continued in [[tail-p0-residual-equal-i2m]]; the 6,186 strict-gap rows become P1, see [[tail-p1-strict-gap-smoke]]. Part of [[tail-obligations]].
- The length sublemma only shows that the outside competitors are shorter; that “shorter competitors cannot produce duplicate cone representatives” still needs a proof in terms of the cone language.

## Reproduction

```bash
cd project
python3 scripts/build_tail_equal_bound_non_tie_classifier_all_outside_v2.py
python3 scripts/build_tail_refined_gap_obligations_all_outside_v2.py
```

## Sources

- Main project `reports/large-label-tail-equal-bound-non-tie-classifier-all-outside-v2.md`
- Main project `reports/large-label-tail-refined-gap-obligations-all-outside-v2.md`
- Main project `progress.md`, section 2026-09-06 (“key correction: among the 3,857 rows of D4 equal-bound non-tie …” and the next entry)
