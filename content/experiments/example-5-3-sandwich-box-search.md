## 问题

[[example-5-3]] 有两个达到 \(N(W)=6\) 的最大 core。在有限长度盒内，[[sandwich-necessary]] 的条件是否被违反？与结构常数盒不同，这是对必要条件的直接、非平凡的反例搜索。

## 方法

研究仓库 `sagecode/sandwich_additivity_search.py`：

1. 枚举 \(\ell\le8\) 的元素；
2. 对每个 core 过滤 \(\ell(xw_I)=\ell(x)+6\) 与 \(\ell(w_Iy)=6+\ell(y)\) 的 \(x,y\)（即 [[coset-representatives]] 意义下两侧分别可加）；
3. 精确检查 \(\ell(xw_Iy)<\ell(x)+6+\ell(y)\)；失败时输出约化字、三项长度和缺陷。

## 规模与参数

- 每侧枚举 516 个元素（长度 \(\le8\)）。
- \(I=\{1,2\}\)：130 个可加候选，\(130^2=16{,}900\) 对，255 秒。
- \(I=\{2,3,4\}\)：71 个可加候选，\(71^2=5{,}041\) 对，93 秒。
- 合计 21,941 对，约 348 秒。

## 结果

两个 core 均未发现反例。报告给出耗时外推（长度 10 约 39 分钟、长度 12 约 4.1 小时，非严格 benchmark）。

## 结论与局限

- 通过只排除盒内反例。外推说明扩大方盒不是主要路线，应改用有限状态压缩。
- 被 [[example-5-3-sandwich-automaton]] 取代：后者对全部词长证明了两个 core 的 sandwich 可加；本搜索此后只保留为回归测试。130/71 的候选计数在 [[example-5-3-automaton-prototype]] 中被复现。

## 复现

```bash
cd research
sage -python sagecode/sandwich_additivity_search.py --x-max-length 8 --y-max-length 8
```

## 出处

- 研究仓库 `reports/sandwich-search-results.json`（`generated_at` 2026-09-01T04:28Z，每个 core 的 `pairs_checked` 与 `elapsed_seconds`）
- 研究仓库 `reports/computational-verification.md` §10（含耗时外推表）
- 研究仓库 `reports/maximal-spherical-sandwich.md`“当前可靠状态”
- 主项目 `progress.md` 2026-09-01
