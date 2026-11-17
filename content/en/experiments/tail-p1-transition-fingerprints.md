## Question

How many local transition shapes do the 329 connected interface classes of P1 have in the cone automaton? Are these shapes stable in \(M\)? If finitely many fingerprints are stable for all \(M\), an argument uniform in \(M\) can be written class by class, one fingerprint at a time.

## Method

For each interface class take one representative template, rebuild the Brink–Howlett automaton and the minimal cone partition at a given \(M\) ([[cone-type-automaton]]), and check:

- the target right descent set has a unique shortest cone representative;
- the representative word follows the pattern of the longest target word;
- there are no transitions in the target's descent directions;
- the ascent transitions of the outside generators leave the target cone.

These local data (with the concrete state numbers, which vary with \(M\), removed) are recorded as the transition fingerprint. First a single-point audit at \(M=25\), then a comparison of stability at \(M=17,25,40\).

## Scale and parameters

329 classes (\(I_2(M)\) 286, \(A_1\times I_2(M)\) 43); 2026-09-07 12:29–14:09.

## Result

- \(M=25\): 0 failures, 27 transition fingerprints, largest elementary / cone states 289 / 289; the full 27-row fingerprint table was exported (with representative edge signatures, class indices and target shapes); `outside_same_cone` is empty for every class, and the total number of defined transitions in the target's descent directions is 0.
- \(M=17,25,40\): 329/329 classes stable, 0 unstable, 0 failures; the largest state counts are 193, 289, 469 respectively.
- The 27-row table and its class total of 329 were encoded in Lean (`P1FiniteFingerprintEvidence.lean`, `P1FingerprintRepresentatives.lean`, `P1CaseMetadata.lean`, `P1TransitionStabilityEvidence.lean`) and checked with `rfl`.

## Conclusions and limitations

- Evidence at finite \(M\) (`closed = false`). The two core gaps of P1 remain: the stability / correctness of the 27 fingerprints for all \(M\), and the semantic bridge “bad duplicate representative ⇒ there is an outside competitor of length \(\ge\ell(w_I)\)”, see [[tail-proof-drafts]]. Part P1 of [[tail-obligations]].
- The main project's `progress.md` records the largest state count of the single-point audit at \(M=25\) as 469/469, which disagrees with the 289/289 in the report and the JSON; this page follows the report and the JSON and takes 289 (469 is the value for \(M=40\)).

## Reproduction

```bash
cd project
sage -python scripts/audit_tail_p1_connected_transition_fingerprints_all_outside_v2.py --M 25
sage -python scripts/audit_tail_p1_transition_fingerprint_stability_all_outside_v2.py
```

## Sources

- Main project `reports/large-label-tail-p1-connected-transition-fingerprints-all-outside-v2.md` (the 27-row fingerprint table) and the corresponding JSON (`max_elementary_state_count = 289`)
- Main project `reports/large-label-tail-p1-transition-fingerprint-stability-all-outside-v2.md`
- Main project `reports/large-label-tail-p1-transition-fingerprint-case-proof.md`
- Main project `progress.md`, section 2026-09-06 (the two entries on transition fingerprints and stability)
