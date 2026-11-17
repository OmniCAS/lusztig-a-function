## 问题

[[sandwich-necessary]] 对固定 \((W,I)\) 量化了无穷多个 \(x,y\)。能否把它改写成有限可判定的问题，从而对整族 Coxeter 矩阵做全长度判定？

## 方法

令 \(\mathcal T(w)=\{u:\ell(wu)=\ell(w)+\ell(u)\}\)（[[cone-types]]）。

1. \({}^IW=\mathcal T(w_I)\)，且约化字的连续子字仍约化，故 \(\mathcal T(xw_I)\subseteq\mathcal T(w_I)\)（\(x\in W^I\)）。
2. 若 \(\ell(w_I)=N(W)\)，则 \(D_R(xw_I)=I\)：右下降集总是球形的，严格变大会得到比 \(w_I\) 更长的有限抛物最长元（[[descent-set]]、[[spherical-subset]]）。
3. 每个 cone type 有唯一最短代表，且 cone type 决定右下降集（Parkinson–Yau 2022）。

## 规模与参数

纸笔证明；在 Example 5.3 上用 100 状态最小 cone DFA 做了直接核对。

## 结果

对 \(\ell(w_I)=N(W)\)：

\[
\text{sandwich}\iff \mathcal T(xw_I)=\mathcal T(w_I)\ (\forall x\in W^I)\iff w_I\text{ 是右下降集恰为 }I\text{ 的唯一最短 cone-type 代表}.
\]

这就是 [[sandwich-cone-type]]。反例等价于一个严格的 cone-type refinement，即另一个最短代表 \(g=xw_I\ne w_I\)、\(D_R(g)=I\)。Example 5.3 中 \(A_3\) core 的三个 elementary-inversion 状态在最小 DFA 中属于同一 cone type，与等价式一致。

## 结论与局限

- 这一等价把每个固定系统上的问题变成 [[cone-type-automaton]] 上的有限 gate 表检查，是 [[rank4-gate-scan-through-label-7]]、[[rank4-frontier-labels-8-15]] 等全部扫描的判定依据。
- 它不提供一般证明：最大球形下降集能否对应非球型 cone gate，仍是开放问题。试图用“坏 gate 必含更长球形前缀”一步证明的路线已被否定，见 [[gate-prefix-lemma-refuted]]。

## 复现

无独立脚本；判定实现在研究仓库 `sagecode/maximal_spherical_gate_scan.py` 的 gate 唯一性检查中。

## 出处

- 研究仓库 `reports/maximal-spherical-sandwich.md`“一个等价的 cone-type 表述”一节
- 研究仓库 `research/sandwich/two-sided-exploration.md` §3
- 研究仓库 `library/parkinson-yau-2022-cone-types.md`（提交 `f71e720`，2026-09-01）
- 主项目 `progress.md` 2026-09-01（“将 Parkinson–Yau 2022 …纳入 Tag”一条）
