## Content

**Status (November 2026).** The maximal spherical sandwich proposition now holds for every Coxeter group of finite rank: it follows from Conjecture 13.4, which was proved in Tang's preprint and verified by the Lean formalization of this site ([[sandwich-open-question]]). This page records earlier work (up to 2026-10-15) on finding a counterexample or a combinatorial proof in rank 4; “open” here only means that no independent combinatorial proof exists.

**Motivation.** [[large-label-tail]] reduces the rank-4 tail to 16,428 pairs “(symbolic template, target maximizer \(I\))”. For each pair one must prove that, for all \(M\), \(w_I\) is the unique shortest cone representative whose right descent set is exactly \(I\). Proving them one by one is not realistic. The project's approach resembles a large proof by cases: first classify by “how the remaining vertices are attached to the target”, then group by “which mechanism is expected to close it”, and finally rank what is not yet closed as P0–P3 by priority of attack. Each **row** of the tables is a (template, target) pair together with the statement it has to satisfy. Rows are proof obligations, not potential counterexamples.

**First level: attachment types (guards).** Look at the labels between the outside vertices and the target: all commuting, a bounded finite non-commuting label (such as 3), an \(\infty\)-edge, an \(M-1\) edge, an \(M-2\) edge, another \(M\)-edge. Combined with the three target shapes, this gives 16 nonempty guard rows. The current version is called **all-outside v2**: the old version looked at only one outside vertex for rank-2 targets, whereas a rank-2 target has two outside vertices; after the fix, 8,388 of the 16,428 assignments changed, and everything downstream was rebuilt.

**Second level: closing mechanisms D0–D5.** The 16,428 target incidences are divided according to the expected argument:

- D0 commutation absorption (the outside vertex commutes with the whole target, and the direct product can be handled directly): 2, closed;
- D1 exclusion of bounded non-commuting attachments: 1,568;
- D2 “escape” through \(\infty\)-attachments: 1,622;
- D3 target separation in the tie family: 63;
- D4 near-tail length gap: 2,732; non-tie classification at the equal-length bound: 3,857;
- D5 containing several \(M\)-edges: 6,584. The indexing rule “treat each target separately” closed 6,483 of them, and the remaining 101 were moved to the gap layer.

**Gap layer.** If every outside competitor is strictly shorter than the target, the row is called a **strict gap**. There were originally 2,833 strict-gap rows (2,732 plus 101). Of the 3,857 equal-length-bound rows of D4, 3,353 only had an overly conservative upper-bound estimate and became strict gaps after tightening; 504 really have an equal-length \(I_2(M)\) competitor. There are 6,186 strict-gap rows in all (6,115 with gap 1, 71 with gap 2), and pure length arithmetic holds for all of them. In addition, 19 rows on 17 disconnected templates belong to the direct-product case and are separated out.

**Third level: the 9,924 rows still open.**

| Priority | Content | Rows |
|---|---|---:|
| P0 | residual equal-length \(I_2(M)\): right-descent separation | 504 |
| P1 | connected strict gap: exclusion of cone duplicates | 6,167 |
| P2 | attachment lemmas: D1 bounded non-commuting 1,568, D2 infinite edge 1,622 | 3,190 |
| P3 | cone uniqueness in the tie family | 63 |

What each class has to prove:

- **P1**: the target \(I\) is longer than every outside competitor by at least 1. One has to prove: if the cone class with right descent set \(I\) has a second shortest representative (a “bad duplicate”), then an outside spherical competitor of length \(\ge\ell(w_I)\) can be constructed, contradicting the verified length gap. The length arithmetic already holds; what is missing is the semantic bridge “bad duplicate \(\Rightarrow\) long competitor”.
- **P0**: the same template has two disjoint equal-length \(I_2(M)\) targets \(I,J\), and the length argument fails. The route: the cone type determines the right descent set (\(s\in D_R(w)\iff s\notin\mathcal T(w)\)), and \(D_R(w_I)=I\), \(D_R(w_J)=J\) are disjoint, so the two cone types differ; this still has to be lifted to the level of shortest representatives, and all competitors have to be exhausted.
- **P2**: D2 hopes to prove that an \(\infty\)-edge always sends the state out of the target cone, uniformly in \(M\); D1 has to turn attachments with bounded labels into finitely many patterns and exclude them one by one.
- **P3**: \(I_2(M)\) and \(A_1\times I_2(M-1)\) have equal length. The target numbering is already separated; the cone uniqueness of each still has to be proved.

## Intuition

Most cases can be handled by a few mechanisms: length gaps, commutation, escape through infinite edges, right-descent separation. This bookkeeping tracks which mechanism each row should use, and which mechanisms give only length or indexing “bookkeeping” conclusions and which are genuinely about the cone language. All bookkeeping layers are closed; the remaining 9,924 rows are all stuck on the same kind of problem: describing the behaviour of the cone-type automaton for **all** \(M\) (“cone-machine semantics”). No amount of computation at finitely many \(M\) can replace this step.

## Evidence and scope

- **Closed (bookkeeping, arithmetic or indexing level)**: D0 2/2; D5 target indexing 6,483; length arithmetic of the strict gaps 6,186/6,186; direct-product separation 19 rows; D3 separation of target numbering 63/63 (cone uniqueness still open); P0 pairing witnesses and target-level right-descent separation 504/504 (cone separation still open).
- **Evidence at finitely many \(M\)**: P1 was checked on 6,015 templates for \(M\in\{17,25,40\}\), 18,045 cases in all, with 0 nonempty failures; the 6,167 rows of P1 compress to 329 interface classes, only 27 transition fingerprints occur at \(M=25\), and 329/329 are stable across \(M=17,25,40\); P0 passes 756/756 cases at the same three \(M\).
- **Literature**: 7,984 of the 9,924 rows fall into graph classes already proved in the literature, see [[literature-coverage]].
- **Not done**: none of P0–P3 has been closed as a theorem “for all \(M\)”, and the status of the complete certificate is false. Nor do the reports argue that the alphabet of representative labels used by the templates covers all labels (see [[large-label-tail]]).

## Role in the problem

This is the concrete to-do list for settling the sandwich proposition in rank 4, and the object formalized by [[lean-tail-skeleton]]: `P0ResidualMinimalConeSeparation`, `P1ConnectedDuplicateExclusion`, `P2AttachmentConeLemma`, `P3TieConeUniqueness` in Lean correspond one to one to these four classes.

## Common pitfalls

- The 9,924 rows are not 9,924 suspected counterexamples.
- “The length sublemma is closed” is not the same as “the cone lemma is closed”.
- “The target numbering is separated” is not the same as “cone uniqueness is proved”.
- The checks at \(M=17,25,40\) are not a proof for all \(M\).
- The internal codes (D0–D5, P0–P3, G0–G5) are only bookkeeping labels; the same code may have different row counts in different report versions, and all-outside v2 is authoritative.

## Sources

- Main project report `reports/large-label-tail-open-obligation-priority-index-all-outside-v2.md` (P0–P3 and the 9,924 rows)
- Main project report `reports/large-label-tail-symbolic-certificate-status-all-outside-v2.md` (counts of D0–D5)
- Main project report `reports/large-label-tail-transition-guard-index-all-outside-v2.md` (the 16 guard rows)
- Main project report `reports/large-label-tail-refined-gap-obligations-all-outside-v2.md` (6,186 / 504)
- Main project reports `reports/large-label-tail-p0-p3-cone-separation-proof-strategy.md`, `reports/large-label-tail-p1-connected-strict-gap-proof-strategy.md`
- Main project report `reports/large-label-tail-natural-proof-and-lean-roadmap.md`
- Main project `progress.md`, the entries of 2026-09-06
