#!/usr/bin/env bash
# Run `comparator` on every challenge/solution pair of this repository:
#   comparator.json           Theorem 1.3, existence of the Hecke algebra, (1.2), N_L(W)
#   comparator.geometry.json  the statements of §2, §3, §4, §5, Appendix A and Appendix B
#   comparator.bounds.json    the value of the bound: N'(W) L_m, N_L(W), the finite case, Example 5.3
#   comparator.sharp.json     Lusztig's sharp bound: Conjecture 1.1, and N_L(W) is the least bound
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
for config in comparator.json comparator.geometry.json comparator.bounds.json comparator.sharp.json; do
  echo "=== $config"
  "$ROOT/scripts/comparator/run.sh" "$config"
done
