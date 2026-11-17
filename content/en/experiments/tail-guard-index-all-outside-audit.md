## Question

The attachment signatures of [[tail-symbolic-certificate-v1]] take, for each target, the labels of only one outside vertex. For rank-3 targets this is exact (there is only one outside vertex), but the rank-2 \(I_2(M)\) targets have two outside vertices. Does this simplification lose guard information?

## Method

For each maximizer-target incidence, recompute the guard class using all edges from the target to all outside vertices, compare it with the old class one by one, and output samples of disagreement.

## Scale and parameters

16,428 incidences, covering all three families.

## Result

- 8,388 incidences have a different guard class, `downstream_rebuild_required = true`.
- Typical error: because the old index saw only one outside vertex, it classified an incidence as “containing an \(\infty\)-edge” or “small finite non-commuting”, whereas from the all-outside point of view it is in fact “containing an \(M-1\) / \(M-2\) / another \(M\)-edge”.
- All-outside guard counts (examples): in the \(I_2(M)\)-dominant family, “containing another \(M\)-edge” 6,315, “containing an \(M-1\) edge” 3,857, “containing an \(M-2\) edge” 2,562, “containing an \(\infty\)-edge” 1,565, “small finite non-commuting” 1,480.

## Conclusions and limitations

- The guard / clause / refinement layers of the first version of the certificate are all invalid and must be rebuilt from the all-outside incidences, see [[tail-symbolic-certificate-v2]].
- This was the most important self-correction in the certificate engineering: an upstream error in the conventions was found before any closure was claimed. Later documents uniformly note that “the old single-outside-vertex guard input has been superseded”. Part of the process record of [[tail-obligations]].

## Reproduction

```bash
cd project
python3 scripts/audit_tail_guard_index_all_outside_vertices.py
```

## Sources

- Main project `reports/large-label-tail-guard-index-all-outside-audit.md` (counts and the first 20 samples of disagreement)
- Main project `playground/large-label-tail-guard-index-all-outside-audit.json`
- Main project `progress.md`, section 2026-09-06 (“found a key upstream problem of conventions on the proof side”, file time 2026-09-07 03:17)
- Research repository `reports/rank-four-finite-label-frontier-through-22.md`, “Large-label tail status”
