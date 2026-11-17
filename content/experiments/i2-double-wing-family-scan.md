## 问题

把 [[example-5-3]] 的二面体 core 换成更大的 [[dihedral-coxeter-i2m|\(I_2(m)\)]]，保留两个共享中心的 \(A_2\) 翼，是否出现 sandwich 反例？

## 方法

对

\[
M_m=\begin{pmatrix}1&m&2&2\\m&1&3&3\\2&3&1&2\\2&3&2&1\end{pmatrix},\qquad 6\le m\le12,
\]

在 \(\{1,2\}\)（长度 \(m=N(W)\)）上做全长度语言包含判定（[[sandwich-language-certificate]] 的方法）。

## 规模与参数

7 个 case（\(m=6,\dots,12\)），每个 case 中 \(\{1,2\}\) 均达到 \(N(W)=m\)。

## 结果

7 个全部通过，0 反例；每个 core 都压到唯一 saturation state，最多 1 个 cone type。

## 结论与局限

- 与 [[a3-one-node-family-scan]] 合计，完整决定了 93 个（系统，指定 core）的 sandwich 语言包含，涉及 92 个不同的无限 Coxeter 系统（\(m=6\) 的矩阵就是 Example 5.3，在 \(A_3\) 族中以 \((6,2,2)\) 再次出现，两次指定的 core 不同）。
- 只覆盖一个参数方向；\(m\ge8\) 的系统性检查后来由秩 4 前沿扫描（[[rank4-frontier-labels-8-15]] 起）完成。

## 复现

```bash
cd research
sage -python sagecode/sandwich_i2_family_scan.py
```

## 出处

- 研究仓库 `reports/sandwich-i2-double-wing-scan.json`（`summary` 字段）
- 研究仓库 `research/sandwich/two-sided-exploration.md` §6.3
- 主项目 `progress.md` 2026-09-01
