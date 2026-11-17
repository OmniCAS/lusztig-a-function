## 问题

[[sandwich-necessary]] 只对达到 \(N(W)\) 的球形子集陈述。若把条件放宽为“\(I\) 是按包含关系极大的球形子集”（[[spherical-subset]]），命题是否仍成立？

## 方法

在仿射 \(\widetilde C_2\)（[[coxeter-types]]）中做精确长度计算：

\[
M=\begin{pmatrix}1&4&2\\4&1&4\\2&4&1\end{pmatrix},\qquad I=\{1,3\},\quad W_I\cong A_1\times A_1 .
\]

\(I\) 按包含关系极大，但 \(\ell(w_I)=2<N(W)=4\)。

## 规模与参数

单个显式例子，已作为负对照写入研究仓库回归测试。

## 结果

取

\[
x=s_2s_1s_2,\qquad w_I=s_3s_1,\qquad y=s_2s_3s_2,
\]

则 \(\ell(xw_I)=5=3+2\)、\(\ell(w_Iy)=5=2+3\)，但 \(\ell(xw_Iy)=6<3+2+3=8\)。放宽版本为假。

## 结论与局限

- “达到 \(N(W)\)”是必要的限定。必要性证明只产生 \(\ell(w_I)+1\) 次项；当 \(\ell(w_I)<N(W)\) 时它可能仍不越过猜想界，所以这个例子与 Lusztig 猜想不矛盾。
- 该例在 2026-09-01 被“恢复”为显式负对照：此前报告中已提到 \(\widetilde C_2\) 存在较小 maximal core 的反例，这一天写出具体词并加入测试。

## 复现

```bash
cd research
sage -python -m unittest tests.test_sandwich_family_scan -v
```

## 出处

- 研究仓库 `reports/maximal-spherical-sandwich.md`“两个不能省略的限定”
- 研究仓库 `research/sandwich/two-sided-exploration.md` §1
- 研究仓库 `tests/test_sandwich_family_scan.py`（理论负对照测试）
- 主项目 `progress.md` 2026-09-01（“恢复仿射 \(\widetilde C_2\) 的显式负对照”）
