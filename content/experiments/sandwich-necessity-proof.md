## 问题

设等参数、\(N(W)=\max\{\ell(w_I): W_I\text{ 有限}\}\)。若 \(N(W)\) 是 bound，对 \(\ell(w_I)=N(W)\)、\(x\in W^I\)、\(y\in{}^IW\)，是否必有

\[
\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\,?
\]

## 方法

记 \(w=w_I\)、\(N=\ell(w)\)、\(\xi=v-v^{-1}\)。

1. [[longest-element-square]]：\(T_w^2\) 中 \(T_w\) 的系数含唯一最高项 \(\xi^N\)（沿约化字每步都选“停留”分支）。
2. 由 \(x\in W^I\)、\(y\in{}^IW\)（[[coset-representatives]]），\(T_{xw}=T_xT_w\)、\(T_{wy}=T_wT_y\)，故 \(T_{xw}T_{wy}=T_xT_w^2T_y\)。
3. 若整体不可加，展开 \(T_xT_wT_y\) 时某步下降，选停留分支得到含 \(\xi\) 因子的系数；与 \(\xi^NT_w\) 相乘产生次数 \(\ge N+1\) 的系数。
4. 标准基展开属于 \(\mathbb N[\xi]\)，不会被抵消，与 \(N(W)\) 是 bound 矛盾。

## 规模与参数

纸笔证明，等参数陈述；加权版本需把下降步的权与 \(L(w_I)\) 一起记录。

## 结果

[[sandwich-necessary]] 成立：Lusztig 最优界（[[lusztig-conjecture-13-4]]）推出每个达到 \(N(W)\) 的最大球形 longest-element sandwich 长度可加。同一论证也给出 [[nlw-lower-bound]] 的来源。

## 结论与局限

- 必要不充分：sandwich 可加只排除一种制造高次项的机制，乘法路径仍可能在多个较小 spherical 块之间累积贡献。
- “达到 \(N(W)\)”不可删除，反例见 [[affine-c2-negative-control]]。
- 之后的全部 sandwich 扫描（秩 4 前沿、尾部证书）检验的都是这个必要条件，而不是 Conjecture 13.4 本身。

## 复现

无代码；证明全文在研究仓库 `reports/maximal-spherical-sandwich.md`“必要性证明”一节。

## 出处

- 研究仓库 `reports/maximal-spherical-sandwich.md`（Q8，提交 `8564d72`，2026-09-01）
- 研究仓库 `research/literature/boundedness-method-map.md` §4
- 主项目 `progress.md` 2026-09-01（“新增 Q8”一条）
