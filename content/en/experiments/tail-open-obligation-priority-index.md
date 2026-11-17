## Question

After the all-outside v2 rebuild and the equal-bound refinement, which open obligations remain in the proof for the large-label tail? In what order should they be attacked?

## Method

Summarize the artifacts of the v2 layers, subtract the parts already reverified as directly closed (D0 commutation absorption, D5 target index, the disconnected direct-product rows in P1), and divide the rest into four priority levels by the type of lemma that is missing.

## Scale and parameters

First version 9,943 rows; after separating the 19 rows on 17 disconnected templates in P1 as vacuously true direct-product cases, 9,924 rows. 2026-09-07 04:53–04:56.

## Result

| Priority | Obligation | Rows | Templates |
|---|---|---:|---:|
| P0 | residual equal-length \(I_2(M)\): right-descent separation | 504 | 252 |
| P1 | strict gap: exclusion of duplicate cone representatives (connected) | 6,167 | 5,998 |
| P2 | attachment lemmas: D1 bounded non-commuting 1,568 + D2 infinite edge 1,622 | 3,190 | — |
| P3 | cone uniqueness in the tie family (indices already separated) | 63 | 63 |
| total | | 9,924 | |

Reverified but not counted among the open rows: D0 2, D5 target index 6,483, D5 residue 101 (counted under strict gap), D3 index 63, strict length sublemma 2,833 (later extended to 6,186), P1 direct product 19. `complete_certificate = false`.

Recommended order of attack: P0 → P1 → P2 (first D2, then D1) → P3.

## Conclusions and limitations

- This is the authoritative list for [[tail-obligations]], and the source of the bookkeeping numbers in `CertificateClosure.lean` of [[lean-tail-certificate-skeleton]].
- A row is an obligation still to be proved, not a counterexample candidate. Closing the rows needs cone-language / right-descent lemmas, not more counting.
- The literature coverage analysis of 2026-10-15 shows that 7,984 of these rows fall into graph classes covered by the existing literature (see [[tail-literature-coverage]]), but this has not yet been reflected in the priority index itself.

## Reproduction

```bash
cd project
python3 scripts/build_tail_open_obligation_priority_index_all_outside_v2.py
```

## Sources

- Main project `reports/large-label-tail-open-obligation-priority-index-all-outside-v2.md`
- Main project `playground/large-label-tail-open-obligation-priority-index-all-outside-v2.json`
- Main project `progress.md`, section 2026-09-06 (“wrote and ran scripts/build_tail_open_obligation_priority_index_all_outside_v2.py”, and, after the direct-product separation, “the total number of open rows drops from 9,943 to 9,924”)
