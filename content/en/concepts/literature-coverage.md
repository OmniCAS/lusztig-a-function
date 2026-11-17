## Content

**Principle.** If a paper proves \(\deg f_{x,y,z}\le N(W)\) for a class of Coxeter groups, then by LeanProver's [[sandwich-necessary]] the sandwich proposition holds automatically on that class. According to the project's rereading of the original papers on 2026-10-15, the following papers all prove statements of this structure-constant-degree form (Xi §1.4(a) and Zhou §1.2 state explicitly that “\(a\le c\)” and “\(\deg f\le c\)” are equivalent, see [[a-function-vs-degree]]):

- graphs without the label 2 (the Coxeter graph is complete): [[xi-2012-complete-graph]] (equal parameters), [[shi-yang-2016-weighted-complete]] (weighted);
- graphs without the label 3: [[li-shi-2019-no-three]] (weighted, any rank);
- rank 3: [[zhou-2013-rank-three]] (equal parameters).

Accordingly, rank-4 matrices are divided into two kinds: **covered** (no label 2, or no label 3) and **mixed** (both 2 and 3 occur). This criterion looks only at whether the labels 2 and 3 occur, and does not depend on the specific values of the other labels.

**Statistics (LeanProver computational evidence).**

| Object | Total | Covered | Mixed |
|---|---:|---:|---:|
| rows of open tail obligations | 9,924 | 7,984 (80.5%) | 1,940 (spread over 1,862 templates) |
| symbolic tail templates | 12,155 | 9,950 | 2,205 |
| target incidences | 16,428 | 13,741 | 2,687 |
| scanned rank-4 classes (labels \(\le23\)) | 6,270,858 | 5,975,551 (95.3%) | 295,307 (4.7%) |

By the types of [[tail-obligations]], the 1,940 mixed rows split as follows: D1 has 536 rows, D2 has 347 rows, D3 (i.e. P3) has 15 rows, the strict gap (i.e. P1) has 1,002 rows, and the residual equal-length case (i.e. P0) has 40 rows.

**First-step analysis of the mixed rows.** Let the dihedral core of the target be \(\{a,b\}\), \(m_{ab}=M\). For an outside vertex \(r\) to be a left descent of \(w_I\cdot y'\), \((m_{ra},m_{rb})\) must be \((2,2)\) or \(\{2,3\}\): Xi Lemma 2.2 excludes \(m_{ra},m_{rb}\ge3\), and Li–Shi Lemma 2.7 excludes \(\max(m_{ra},m_{rb})\ge4\). Both are [[forbidden-prefix-lemmas]] that look only at local labels, and they hold in every Coxeter group. Among the mixed rows:

- in 1,356 rows all outside vertices are blocked by these two lemmas, so the cancellation with \(p=1\) (first step) in Li–Shi Lemma 2.10 cannot occur;
- 584 rows have an outside vertex attached in the \(\{2,3\}\) pattern (582 rows) or the \((2,2)\) pattern (2 rows). The \(\{2,3\}\) pattern is exactly the local configuration of Zhou's rank-3 case (a), and Example 5.3 consists of two such outside vertices attached to \(I_2(6)\).

## Intuition

Many cases were in fact proved long ago by historical results; it simply had not been noticed before that they can be taken over directly via “bound \(\Rightarrow\) sandwich”. The genuinely new problem shrinks to mixed graphs, which contain both commuting pairs of generators and 3-edges. The first-step analysis explains why 3-edges are crucial: next to a long dihedral core, only an outside vertex that is “joined by a 3-edge at one end and commutes with the other end” can let roots “pass through” the core.

## Evidence and scope

- This depends on published proofs, which the project only cites and has not rechecked line by line. So these 7,984 rows should be recorded as “closed by citation of the literature”, separately from LeanProver computations or Lean proofs.
- The first-step analysis controls only the cancellations with \(p=1\); chains with \(p\ge2\) need a separate argument.
- The covered rows do not yet have Lean witnesses within the project.
- This report uses computation for the classification statistics; it does not rely on computation to close any cone-language lemma.
- For the Burnside statistics of the scanned classes see [[rank4-class-counting]].

## Role in the problem

- It shrinks the genuinely open range of the tail from 9,924 rows to the 1,940 mixed rows.
- It reassesses the scan: 95.3% of the scanned classes lie in graph classes already proved in the literature, and the scan's 0 failures on them amount to a positive control; the new evidence consists only of the 295,307 mixed classes (see [[rank4-frontier]]).
- Combined with [[parabolic-heredity]]: the support subsystem of any counterexample must be a mixed graph of rank \(\ge4\).
- It suggests a route to a handwritten proof: in Li–Shi's argument, “no 3-edges” plays a crucial role in only one place (pushing the labels of the deletion pairs to \(\ge4\)); rerun Li–Shi Lemma 2.10 / Theorem 3.5 for an \(I_2(M)\) core, adding analysis only for “deletion pairs with label 3”. This is an idea from the 2026-10-15 discussion, not verified; see [[open-directions]].

## Common pitfalls

- “Coverage” is about whether the whole rank-4 matrix contains the labels 2 and 3, and has nothing to do with the target core.
- “Complete graph” means that any two vertices have label \(\ge3\) (no 2), not “all labels are finite”.
- The coverage rate 80.5% is counted by open rows; counted by templates it is about 81.9%, and by scanned classes 95.3%; the bases differ.

## Sources

- Main project report `reports/large-label-tail-literature-coverage-all-outside-v2.md`
- Main project script `scripts/analyze_tail_literature_coverage_all_outside_v2.py`
- Main project `progress.md` 2026-10-15
- Xi 2012 §1.4(a), Lemma 2.2; Zhou 2013 §1.2, Lemmas 3.1–3.4; Shi–Yang 2016; Li–Shi 2019 Lemmas 2.7, 2.10, Theorem 3.5
