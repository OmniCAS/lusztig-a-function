## 陈述

记 \(\mathcal{H}_{\le0}=\bigoplus_w\mathbb{Z}[v^{-1}]\,T_w\)，\(\mathcal{H}_{<0}=\bigoplus_w v^{-1}\mathbb{Z}[v^{-1}]\,T_w\)。

**定理**（Kazhdan–Lusztig 1979；带权版本 Lusztig Theorem 5.2）：对每个 \(w\in W\)，存在唯一的 \(c_w\in\mathcal{H}_{\le0}\) 满足

\[
\overline{c_w}=c_w,\qquad c_w\equiv T_w\pmod{\mathcal{H}_{<0}} .
\]

\(\{c_w\}\) 是 \(\mathcal{H}\) 的 \(\mathcal{A}\)-基，称为 **Kazhdan–Lusztig 基**。写 \(c_w=\sum_yp_{y,w}T_y\)，则

\[
p_{w,w}=1,\qquad p_{y,w}=0\ \text{除非}\ y\le w,\qquad p_{y,w}\in v^{-1}\mathbb{Z}[v^{-1}]\ (y<w).
\]

当所有 \(L(s)>0\) 时，对 \(y\le w\) 还有 \(p_{y,w}=v^{-L(w)+L(y)}+(\text{更高次项})\)（Lusztig Proposition 5.4(a)），所以 \(c_w\) 的支撑恰是 Bruhat 区间 \([e,w]\)。

## 直观理解

在 [[bar-involution]] 下，\(T_w\) 不是不变的。KL 基是对 \(T_w\) 的“最小修正”：只添加系数在 \(v^{-1}\mathbb{Z}[v^{-1}]\) 中、指标比 \(w\) 小的项，使结果 bar 不变。存在性靠对 \(\ell(w)-\ell(y)\) 归纳逐项构造，唯一性来自：\(\mathcal{H}_{<0}\) 中唯一的 bar 不变元是 0（Lusztig 5.2(e)）。

与经典记号的关系（等参数）：Lusztig 的 \(c_w\) 对应 Kazhdan–Lusztig 的 \(C'_w\)，且 \(p_{y,w}=v^{\ell(y)-\ell(w)}P_{y,w}(v^2)\)，其中 \(P_{y,w}\) 是 KL 多项式。（归一化不同，引用时需换算。）

## 例子

- **秩 1**：\(c_s=T_s+v^{-L(s)}\)（Lusztig 5.5）。
- **等参数二面体群**：\(c_w=\sum_{y\le w}v^{-\ell(w)+\ell(y)}T_y\)（Lusztig Proposition 7.3）。在 A₂ 中
\[
c_{st}=T_{st}+v^{-1}(T_s+T_t)+v^{-2},\qquad c_{sts}=T_{sts}+v^{-1}(T_{st}+T_{ts})+v^{-2}(T_s+T_t)+v^{-3}.
\]
可直接验证 \(c_{st}=c_sc_t=(T_s+v^{-1})(T_t+v^{-1})\)：右边是 bar 不变元的乘积，且展开后正好满足三角条件。
- **不等参数**时公式不同：Lusztig §7.4–7.6 给出 \(L(s_2)>L(s_1)\) 的二面体群的显式公式。

## 在本问题中的作用

KL 基是定义 \(a\)-函数与胞腔的基：\(c_xc_y=\sum_zh_{x,y,z}c_z\)（[[kl-structure-constants]]）。由于 \(p_{y,w}\in\mathbb{Z}[v^{-1}]\)，标准基结构常数的 bound \(N\) 自动给出 \(h_{x,y,z}\) 的同一个 bound（Lusztig 13.1、13.5），所以 Chen–Hu 只需在标准基上工作就能推出 \(a\)-函数有界（[[a-function-vs-degree]]）。

## 常见误区

- \(p_{y,w}\) 不是 KL 多项式本身，而是它的归一化版本；“\(\deg P_{y,w}\le(\ell(w)-\ell(y)-1)/2\)”在这里表现为 \(p_{y,w}\in v^{-1}\mathbb{Z}[v^{-1}]\)。
- 等参数时 KL 多项式系数非负（Elias–Williamson 证明的 KL 正性），这是等参数下验证 P1–P15 的关键输入；不等参数时缺少这类正性，P1–P15 一般仍开放（[[lusztig-p1-p15]]）。

## 出处

- Kazhdan–Lusztig, *Representations of Coxeter groups and Hecke algebras*, Invent. Math. 53 (1979)。
- Lusztig 2003, §5.1、Theorem 5.2、§5.3、Proposition 5.4、§5.5、Proposition 7.3、§7.4–7.6、§13.1、Lemma 13.5。
- 项目报告 `definitions-and-theorems.md` 定义 6。
