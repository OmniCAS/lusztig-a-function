## Question

Beyond the scans of finitely many layers and the checks at finite \(M\), can one write a natural-language proof, uniform in all \(M\ge17\), that each maximizer \(I\) of the three tail families ([[tail-maximizer-reduction]]) has a unique shortest cone representative with right descent set \(I\) ([[sandwich-cone-type]])?

## Method

A series of drafts and specification documents, narrowing the gap step by step:

1. **Draft of a parametric proof** (09-06): normal form of the longest word, linear growth of the state counts; proposes the “attachment invariance lemma”.
2. **Obligation list and lemma decomposition** (09-06): five parts — cone-gate equivalence and the normal form of bad gates, the classification of maximizers, the shape of the longest-word representatives, attachment invariance, sufficiency of the symbolic certificate; the decomposition was produced by a read-only subtask and then written in.
3. **Input specifications for the certificate / checker** (09-06, 09-07): define the data contracts of the symbolic certificate and of the next-level checker.
4. **Natural proof and Lean roadmap** (09-07): routes of attack and Lean interfaces for each lemma, organized by P0–P3.
5. **P0/P3 separation strategy** and **P1 strict-gap strategy** (09-07).
6. **Proof target “same cone preserves right descents”** (09-07).

In addition, three subagents were once dispatched in parallel to work on natural-language proof strategies for P1, P0+P3 and P2 respectively; all three timed out at 600 seconds without output, and nothing from them was used as proof input.

## Scale and parameters

Ten documents; for the size of the corresponding open obligations see [[tail-open-obligation-priority-index]] (9,924 rows).

## Result

The gap was compressed into a few explicit semantic bridges:

- **P1**: “bad duplicate representative ⇒ there is an outside spherical competitor \(J\) with \(\ell(w_J)\ge\ell(w_I)\)”, contradicting the strict gap; in addition, the stability and correctness of the 329 classes / 27 transition fingerprints for all \(M\). The documents explicitly mark the former as the main mathematical gap of P1.
- **P0 / P3**: “same cone language ⇒ same right descent set”. The argument given: for generators, \(g\in\mathcal T(w)\iff\ell(wg)=\ell(w)+1\iff g\notin D_R(w)\); so equal cones give equal single-letter membership, hence equal right descent sets. This needs to be formalized for the concrete Brink–Howlett machines, and it has to be confirmed that Sage's computed partition really is cone-language equivalence.
- **P2**: “a duplicate of the same target ⇒ a bounded spherical competitor” for D1, and root-chain escape along infinite edges for D2.

## Conclusions and limitations

- There is no completed proof; all documents carry the disclaimer “not a completed proof”. Several wrong statements that must be avoided were fixed in writing: one may not claim that a maximizer must contain the largest edge; scans of finitely many layers and checks at finite \(M\) cannot be taken as a tail theorem; a strict length difference does not by itself imply the exclusion of cone duplicates; for the two tied maximizers, uniqueness must be stated separately.
- If “same cone preserves right descents” fails at the level of the Sage implementation (the computed partition being coarser than cone-language equivalence), the documents give a plan for a reverse search; the finite checks have so far found no failure of this kind.
- Developed in parallel with the formalization work [[lean-tail-certificate-skeleton]]. Part of [[tail-obligations]] and [[large-label-tail]].

## Reproduction

Nothing executable.

## Sources

- Main project `reports/large-label-tail-parameter-proof-draft.md`, `-proof-obligations.md`, `-lemma-decomposition.md`
- Main project `reports/large-label-tail-symbolic-certificate-input-spec.md`, `-next-verifier-input-spec.md`
- Main project `reports/large-label-tail-natural-proof-and-lean-roadmap.md`
- Main project `reports/large-label-tail-p0-p3-cone-separation-proof-strategy.md`, `-p1-connected-strict-gap-proof-strategy.md` (Lemma 6 and “Bottom line”)
- Main project `reports/large-label-tail-p1-transition-fingerprint-case-proof.md`, `-same-cone-preserves-right-descents-proof-target.md`
- Main project `progress.md`, section 2026-09-06 (subtask `deleg_d5635a44` completed; “three-way fan-out of subagents for natural-language proof strategies … all timed out at 600s”)
