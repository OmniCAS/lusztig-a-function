## 问题

[[example-5-3]] 的两个最大 core \(\{1,2\}\cong I_2(6)\) 与 \(\{2,3,4\}\cong A_3\)，是否对所有词长满足 [[sandwich-necessary]] 的长度可加性？

## 方法

固定 \(I\)，三个语言 \(\operatorname{Red}(W^I)\)、\(\operatorname{Red}(w_I)\)、\(\operatorname{Red}({}^IW)\) 都是正则语言；由 \(y\in{}^IW\iff y^{-1}\in W^I\)，第三个可用 Brink–Howlett 自动机的反向 NFA 识别。命题等价于

\[
\operatorname{Red}(W^I)\,\operatorname{Red}(w_I)\,\operatorname{Red}({}^IW)\subseteq\operatorname{Red}(W),
\]

在乘积自动机上检查非约化 sink 是否可达（[[finite-automaton]]、[[cone-type-automaton]]）。同时在 100 状态最小 cone DFA 上直接核对 gate 唯一性（[[sandwich-cone-type]]）。

## 规模与参数

- 174 状态 elementary-inversion 自动机，100 个最小 cone 状态。
- \(I_2(6)\)：126 个积状态；\(A_3\)：127 个积状态。
- 纯 Python（复用研究仓库 `finite_state_bound_certificate.py` 的构造），无需 Sage。

## 结果

- 两个 core 的非约化 sink 均不可达，证书 verdict 为 `proved_for_all_lengths`。
- \(I_2(6)\)：\(W^I\) 对应 39 个自动机状态，乘 \(w_I\) 后全部压到同一状态（恰含 \(I_2(6)\) 的六个正根）。
- \(A_3\)：\(W^I\) 对应 23 个状态，乘 \(w_I\) 后剩 3 个，差别只是一条长度至多 2 的外部 bridge-root 链；三者在最小 DFA 中是同一 cone type。
- 右下降集为 \(\{1,2\}\) 与 \(\{2,3,4\}\) 的最短 cone 代表都唯一，正是对应的 \(w_I\)。

这就是 [[sandwich-language-certificate]] 在 Example 5.3 上的实例。

## 结论与局限

- Example 5.3 的 sandwich 命题对全部词长成立；取代了有限盒搜索 [[example-5-3-sandwich-box-search]] 与原型 [[example-5-3-automaton-prototype]]。
- 这一结论弱于 [[example-5-3-finite-state-certificate]]（后者直接证明最优界），但给出了 gate 唯一性的直接有限证书，并启发了后续“interface 深度与分叉”的反例构造方向。

## 复现

```bash
cd research
python3 sagecode/sandwich_automaton_certificate.py     # 重新生成，应与已提交证书无 diff
```

## 出处

- 研究仓库 `certificates/example-5.3-sandwich-automaton.json`（`verdict`、`cases`）与 `certificates/README.md`
- 研究仓库 `research/sandwich/two-sided-exploration.md` §3“Example 5.3 的状态压缩”
- 研究仓库 `reports/example-5.3-finite-state-proof.md`、`reports/maximal-spherical-sandwich.md`
- 主项目 `progress.md` 2026-09-01、2026-09-04（重新生成无 diff）
