## Question

Which regularities in the finite-\(M\) check data of the P1 connected hard core (6,167 rows / 5,998 templates) can be lifted to proof inputs uniform in \(M\)?

## Method

On the results of [[tail-p1-strict-gap-smoke]], four read-only analyses are done and a quotient for planning the proof is constructed:

1. **Patterns of cone representative words**: is the unique cone representative of every non-vacuous target the canonical longest word inside the target?
2. **Interface consistency**: map every check record back to its connected row and interface class, and check that every class has a legitimate representative word at each of the three values of \(M\);
3. **Linearity of state counts**: are the elementary / cone state counts of each template collinear at the three points \(M=17,25,40\)?
4. **Blueprints of the longest target words**: does every connected target have the internal shape needed to define a blueprint of the longest word for all \(M\)?
5. **Coarse interface quotient**: compress the rows into interface classes, keeping the family, the target shape, the labels inside the target, the label categories of the interface, the gap, the source and the outside upper bound.

## Scale and parameters

6,167 rows, 5,998 templates, 18,546 target representative words, 18,501 target checks (45 further disconnected records were skipped). 2026-09-07 05:15–09:29.

## Result

- Representative words: 0 failures; 17,763 are alternating longest words of \(I_2(M)\), 783 are longest words of \(A_1\times I_2(M)\) (one point times an alternating longest word).
- Interface consistency: the 329 interface classes are all covered at the three values of \(M\), 0 failures.
- Linearity: 0 templates violate three-point linearity; there are 311 distinct elementary formulas and 297 cone formulas (the most common being, e.g., \(4M+40\), \(6M+28\)); but within the same coarse interface class there are 458 groups with non-uniform formulas, which shows that the coarse interface classes are not yet enough to give a single formula for the state count.
- Blueprints: 6,167 rows, 0 failures (\(I_2(M)\) 5,921, \(A_1\times I_2(M)\) 246).
- Coarse interface quotient: 329 classes, class sizes 1–256 (the three largest 256 / 192 / 120).

## Conclusions and limitations

- These are all proof inputs at finite \(M\) (`closed = false`); they do not constitute a proof of the exclusion of duplicates in the cone language.
- The 329 classes became the units of the later audit of transition fingerprints, see [[tail-p1-transition-fingerprints]]; the finer target-preserving raw pattern quotient hardly compresses at all, see [[tail-p1-pattern-quotient]]. Part P1 of [[tail-obligations]].

## Reproduction

```bash
cd project
python3 scripts/analyze_tail_p1_cone_representative_patterns_all_outside_v2.py
python3 scripts/analyze_tail_p1_connected_interface_smoke_consistency_all_outside_v2.py
python3 scripts/analyze_tail_p1_cone_state_linear_growth_all_outside_v2.py
python3 scripts/analyze_tail_p1_blueprint_feasibility_all_outside_v2.py
python3 scripts/build_tail_p1_connected_interface_quotient_all_outside_v2.py
```

## Sources

- Main project `reports/large-label-tail-p1-cone-representative-patterns-all-outside-v2.md`
- Main project `reports/large-label-tail-p1-connected-interface-smoke-consistency-all-outside-v2.md`
- Main project `reports/large-label-tail-p1-cone-state-linear-growth-all-outside-v2.md` (distribution of the formulas)
- Main project `reports/large-label-tail-p1-blueprint-feasibility-all-outside-v2.md`, `-p1-connected-interface-quotient-all-outside-v2.md`
- Main project `progress.md`, section 2026-09-06 (the corresponding five entries)
