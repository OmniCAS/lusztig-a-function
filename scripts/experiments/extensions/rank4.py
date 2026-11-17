import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from infinite_f import run
inf = 0
# Example 5.3 of Chen-Hu: m(0,1)=6, m(1,2)=m(1,3)=3, the other pairs commute
ex53 = [[1, 6, 2, 2], [6, 1, 3, 3], [2, 3, 1, 2], [2, 3, 2, 1]]
cyc = [[1, 4, 2, 3], [4, 1, 3, 2], [2, 3, 1, 3], [3, 2, 3, 1]]     # 4-cycle with labels 4,3,3,3
mixed = [[1, 3, inf, 2], [3, 1, 4, 2], [inf, 4, 1, 3], [2, 2, 3, 1]]
for name, m, L, R in [("Example 5.3, L=l", ex53, [1, 1, 1, 1], 6),
                      ("Example 5.3, L=(2,1,1,1)", ex53, [2, 1, 1, 1], 6),
                      ("Example 5.3, L=(1,3,3,3)", ex53, [1, 3, 3, 3], 6),
                      ("4-cycle 4,3,3,3", cyc, [1, 1, 1, 1], 6),
                      ("rank 4 mixed (3,inf,4,3 ...)", mixed, [1, 1, 1, 1], 6)]:
    run(name, m, L, R)
