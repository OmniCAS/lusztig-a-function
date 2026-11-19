#!/usr/bin/env bash
# Run `comparator` on every challenge/solution pair of this repository:
#   comparator/main.json           Theorem 1.3, existence of the Hecke algebra, (1.2), N_L(W)
#   comparator/geometry.json  the statements of §2, §3, §4, §5, Appendix A and Appendix B
#   comparator/bounds.json    the value of the bound: N'(W) L_m, N_L(W), the finite case, Example 5.3
#   comparator/sharp.json     Lusztig's sharp bound: Conjecture 1.1, and N_L(W) is the least bound
#   comparator/kl.json        the Kazhdan-Lusztig basis, Lusztig's Lemma 13.5, the a-function and a <= N_L(W)
#   comparator/cells.json     the data behind Lusztig's conjectures P1-P15 exists and is unique (P1-P15 are not proved)
#   comparator/boundary.json  the statements of Tang's Propositions 4.6, 5.1, 5.5 and Theorem 5.4 (proved by another argument)
#   comparator/deductions.json  the facts of Lusztig's book behind P1-P15 and Lusztig's deductions 14.4-14.14 (P1-P15 are not proved)
#   comparator/extensions.json  parabolic subgroups are Coxeter systems; the local sharp bound; arbitrary rank; the sandwich property
#   comparator/lowestcell.json  the top coefficients of the h_{x,y,z} and the lowest two-sided cell, any positive weight
#   comparator/counterexampleb2.json  Lusztig's auxiliary statement P-tilde fails for B_2 with weights 1, 2 (kernel computation)
#   comparator/counterexampleb3.json  P-tilde with a(z') = a(z) added fails for B_3 with weights 1, 1, 2 (kernel computation)
#   comparator/weights.json   signed weights (structure constants, local bound); the weights of deletion sequences
#   comparator/affinea2.json  f_{x,x,x} = 2 xi^3 + xi for x = s0 s1 s0 s2 s0 s1 s0 in affine A_2, L = length
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
for config in comparator/main.json comparator/geometry.json comparator/bounds.json comparator/sharp.json comparator/kl.json comparator/cells.json comparator/boundary.json comparator/deductions.json comparator/extensions.json comparator/lowestcell.json comparator/counterexampleb2.json comparator/counterexampleb3.json comparator/weights.json comparator/affinea2.json; do
  echo "=== $config"
  "$ROOT/scripts/comparator/run.sh" "$config"
done
