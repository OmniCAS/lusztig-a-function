## Question

After the label-15 layer had been scanned, the project tried to move from layer-by-layer scanning to a parametrized argument: when the largest finite label is \(M\), which \(N(W)\)-maximizing spherical cores do not contain the largest edge? If for \(M\ge17\) every maximizer contains the largest edge, the tail only has to handle cores containing an [[dihedral-coxeter-i2m|\(I_2(M)\)]] edge.

## Method

- Fix the largest edge \(M=(0,1)\); the other five edges take values in \(\{2,\dots,15,\infty\}\); divide out the swap of the two ends of the largest edge and the swap of the two outside vertices.
- The fast version `classify_large_label_tail_fast.py` does not construct Sage reflection groups: the proper parabolic subgroups in rank 4 have rank \(\le3\), and their finiteness and longest lengths are determined by formulas in the labels ([[finite-coxeter-classification]]).
- The slow version `classify_large_label_tail.py` recomputes independently with Sage reflection groups.

## Scale and parameters

192,241 connected interface templates; the length classification uses \(M=16\) as the representative value. The fast version wrote its output at 2026-09-06 02:46 CST, the slow version at 06:03 CST; the classification counts of the two agree (the exact running times were not recorded).

## Result

- Classification counts: \((16,\text{all contain }M,1)\) 190,260; \((17,\text{all contain }M,1)\) 1,666; \((16,\text{some omit }M,2)\) 314; \((16,\text{some omit }M,3)\) 1.
- For \(M=16\), 315 templates have a maximizer not containing \(M\), all with \(N=16\), coming from ties between \(I_2(16)\) and cores with smaller labels such as \(I_2(15)\times A_1\); this critical layer is fully covered by [[rank4-frontier-label-16-raw]].
- Under the assumption “the other labels are \(\le15\)”, for \(M\ge17\) a proper spherical core not containing \(M\) has length \(\le16<M\), so every maximizer contains the largest edge.

## Conclusions and limitations

- That assumption does not cover the full 17 layer: the other edges can also take the labels 16 and 17, which produces new ties. Extrapolating the conclusion to “for \(M\ge17\) a maximizer must contain the designated largest edge” is wrong, see [[tail-max-edge-containment-refuted]].
- Superseded by [[tail-maximizer-reduction]], which does not restrict the other labels and gives the correct three family shapes. Part of the early work on [[large-label-tail]].

## Reproduction

```bash
cd project
python3 scripts/classify_large_label_tail_fast.py            # writes playground/large-label-tail-templates-fast.json
sage -python scripts/classify_large_label_tail.py   # slow Sage recomputation
```

## Sources

- Main project `reports/rank4-finite-label-frontier-through-16.md`, “Large-label tail classification”
- Main project `playground/large-label-tail-templates-fast.json` and `large-label-tail-templates.json`, their `summary` (`classification_counts`) and the corresponding `.log`
- Main project `progress.md` 2026-09-06 (the two entries “further classification showed that the statement above needs refinement” and “rechecked and corrected the boundary of the tail proof”)
