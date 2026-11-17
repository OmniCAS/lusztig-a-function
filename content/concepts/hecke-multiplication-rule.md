## 陈述

在 [[hecke-algebra]] \(\mathcal{H}\) 中，对 \(w\in W\)、\(s\in S\)，记 \(\xi_s=v^{L(s)}-v^{-L(s)}\)，有

\[
T_wT_s=\begin{cases}T_{ws}, & \ell(ws)>\ell(w),\\ T_{ws}+\xi_s\,T_w, & \ell(ws)<\ell(w).\end{cases}
\]

左乘的对称版本：\(\ell(sw)>\ell(w)\) 时 \(T_sT_w=T_{sw}\)；\(\ell(sw)<\ell(w)\) 时 \(T_sT_w=T_{sw}+\xi_sT_w\)。

证明（降长情形）：令 \(w'=ws\)，则 \(\ell(w')=\ell(w)-1\)，\(T_w=T_{w'}T_s\)，于是

\[
T_wT_s=T_{w'}T_s^2=T_{w'}(\xi_sT_s+1)=\xi_sT_w+T_{ws}.
\]

## 直观理解

右乘一个生成元时，若长度上升，就像在群里一样“走一步”；若长度下降（\(s\) 是右下降，[[descent-set]]），则**分叉**成两支：

- **移动支**：\(T_{ws}\)，系数不变；
- **停留支**：\(\xi_sT_w\)，元素不动，系数乘上 \(\xi_s\)，次数增加 \(L(s)\)。

所有次数都来自停留支。是否分叉由 [[descent-root-criterion]] 判定：\(\ell(ws)<\ell(w)\iff w\alpha_s\in\Phi^-\)。规则中没有减号，这是后面“无相消”论证的根源。

## 例子

- **秩 1**：\(T_sT_s=T_e+\xi_sT_s\)。
- **A₂**：\(T_{st}T_s=T_{sts}\)（升长）；\(T_{sts}T_s=T_{st}+\xi T_{sts}\)（降长，因为 \(sts\cdot s=st\)）。
- **Ã₁**：\(T_{st}T_t=T_s+\xi_tT_{st}\)；\(T_{st}T_s=T_{sts}\)。

## 在本问题中的作用

这是全部 Hecke 计算的原子操作。把它沿 \(y\) 的约化字反复使用，就得到 [[deletion-expansion]] 与 Chen–Hu 式 (1.2)；每一次选择停留支，就是一次“删除”，在几何上对应 gallery 穿过的一面墙 \(H_n\)（[[chamber-path]]）。附录 B 的归纳证明也从 \(T_xT_{ys}=\sum_z f_zT_zT_s\) 出发，按本规则把每项拆成 \(f_zT_{zs}\) 与 \(f_z\xi_sT_z\)（\(zs<z\) 时）两类。

## 常见误区

降长时“停留支”保留的是原来的 \(T_w\)，不是 \(T_{ws}\)；记反了会把删除展开中的 \(z_I\) 算错。

## 出处

- Lusztig 2003, §3.2（左乘规则）、Proposition 3.3 证明中的算子 \(Q_s\)（右乘规则）。
- Chen–Hu, arXiv:2503.06432v10, §1.1（定义关系）、附录 B（\(T_xT_{ys}\) 的拆分）。
- 项目报告 `definitions-and-theorems.md` 定义 4；`proof-strategy.md` §1。
