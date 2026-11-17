## Question

For rank-4 systems with largest finite label \(M\ge17\), can “every \(N(W)\)-maximizer contains some designated largest \(M\)-edge” serve as the inductive statement for the tail? This is the natural extrapolation of the conclusion of [[tail-template-classification-m16]], which holds when the other labels are \(\le15\).

## Method

In the summary scans of the full label-17 and label-18 layers ([[rank4-frontier-labels-17-23-summary]]), count `contains_required_edge` / `omits_required_edge` for each maximizing parabolic subgroup.

## Scale and parameters

313,276 classes in the 17 layer, 419,322 in the 18 layer; the count was continued in each later layer up to 23.

## Result

- In the 17 layer, 392 maximizer instances do not contain the required 17-edge; in the 18 layer, 442; in layers 19–23 the numbers are 495, 551, 610, 672, 737.
- Rank 3 occurs in the distribution of maximizer ranks (for example \(\{2:363{,}018,\ 3:2{,}840\}\) in the 17 layer), and the kept samples show that these exceptions are exactly the \(A_1\times I_2(M-1)\) tied with \(I_2(M)\).

## Conclusions and limitations

- The inductive statement is false: in a full layer the other edges can take \(M-1\), and the longest element of \(A_1\times I_2(M-1)\), of length \(M\), ties with \(I_2(M)\) without containing the largest edge.
- The corrected statement is the three-family classification of [[tail-maximizer-reduction]]; later documents list “do not claim that in all cases with \(M\ge17\) the maximizers contain the largest edge” among the wrong statements that must be avoided. Part of [[large-label-tail]].
- These maximizers themselves still satisfy gate uniqueness; they are not sandwich counterexamples.

## Reproduction

Reading the merged summary is enough:

```bash
cd project
python3 -c "import json;d=json.load(open('playground/rank4-label17-summary-full/rank4-label17-raw-summary-combined.json'));print(d['maximizer_contains_required_counts'],d['maximizer_rank_counts'])"
```

## Sources

- Main project `progress.md` 2026-09-06 (the two entries on completing labels 17 and 18: “this shows that ‘contains some designated largest edge’ is not a correct global inductive statement”)
- Research repository `reports/rank-four-finite-label-frontier-through-22.md`, “Full max-label layer structural counters”
- Main project `reports/large-label-tail-lemma-decomposition.md`, “False statements to avoid”
