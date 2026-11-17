## 定义

按 Lusztig 2003 §8.1（任意正权 \(L\)）。对 \(z\in W\)，令 \(D_z:\mathcal H\to\mathcal A\) 为取 \(c_z\) 系数的线性函数：\(D_z(c_w)=\delta_{z,w}\)，其中 \(\{c_w\}\) 是 [[kl-basis|KL 基]]。对 \(w,w'\in W\)：

- \(w\leftarrow_L w'\)：存在 \(s\in S\) 使 \(D_w(c_sc_{w'})\ne 0\)；
- \(w\leftarrow_R w'\)：存在 \(s\in S\) 使 \(D_w(c_{w'}c_s)\ne 0\)。

\(w\le_L w'\) 指存在链 \(w=w_0\leftarrow_L w_1\leftarrow_L\cdots\leftarrow_L w_n=w'\)；\(\le_R\) 类似；\(\le_{LR}\) 允许链中每一步取 \(\leftarrow_L\) 或 \(\leftarrow_R\)。它们都是[[poset|预序]]，对应等价关系 \(\sim_L,\sim_R,\sim_{LR}\) 的等价类分别称为**左胞腔、右胞腔、双边胞腔**。

由于 \(\{c_s\}\) 生成 \(\mathcal H\)，等价地：\(w\le_L w'\) 当且仅当 \(c_w\) 以非零系数出现在某个 \(hc_{w'}\)（\(h\in\mathcal H\)）中；于是 \(\bigoplus_{w\le_L w'}\mathcal A c_w\) 是左理想（Lemma 8.2）。基本性质：

- \(w\le_L w'\iff w^{-1}\le_R w'^{-1}\)；
- \(w\le_L w'\Rightarrow R(w')\subseteq R(w)\)，所以左胞腔内右下降集为常数（Lemma 8.6）；
- \(h_{x,y,z}\ne 0\Rightarrow z\le_R x,\ z\le_L y\)（§13.1(d)）。

Kazhdan–Lusztig 1979 在等参数情形用 \(\mu(y,w)\) 与下降集给出了等价的原始定义。

## 直观理解

胞腔是 KL 基在乘法下的“不可再分的块”。\(\le_L\) 给出左理想的过滤，相邻两层的商就是胞腔表示（§8.3）。[[a-function]] 是这个序的数值刻画：猜想 P4 说 \(z'\le_{LR}z\Rightarrow a(z')\ge a(z)\)，所以越“低”的胞腔 \(a\) 越大，最低处就是[[lowest-two-sided-cell]]。

## 例子

**\(I_2(m)\)，等参数**（§8.7，记 \(1_k=s_1s_2s_1\cdots\)、\(2_k=s_2s_1s_2\cdots\)，各 \(k\) 个字母）。左胞腔为 \(\{e\}\)、\(\{w_0\}\)，以及按右下降集分开的两块，各含 \(m-1\) 个元素；以 \(m\) 偶为例，其中一块是 \(\{2_1,1_2,2_3,\dots,2_{m-1}\}\)，即全部以 \(s_2\) 结尾的非平凡非最长元。双边胞腔是 \(\{e\}\)、\(\{w_0\}\)、\(W\setminus\{e,w_0\}\)，\(a\) 值分别为 \(0,m,1\)。

**无限二面体，等参数。** 双边胞腔是 \(\{e\}\) 与 \(W\setminus\{e\}\)。

**\(B_2=I_2(4)\)，\(L(s_2)>L(s_1)\)**（§8.8）。双边胞腔变为五个：\(\{e\}\)、\(\{s_1\}\)、\(\{s_2s_1s_2\}\)、\(\{w_0\}\)，以及其余四个元素 \(\{s_2,s_1s_2,s_2s_1,s_1s_2s_1\}\)。取 \(L(s_1)=1,L(s_2)=2\)，由 §13.11 得 \(a\) 值依次为 \(0,1,3,6,2\)，在每个胞腔上是常数。这说明胞腔依赖于 \(L\)。

## 在本问题中的作用

- 有界性之所以重要，很大程度上因为胞腔理论需要它：P1–P15（[[lusztig-p1-p15]]）用 \(a\) 控制胞腔，渐近环 [[asymptotic-ring-j|J]] 按双边胞腔分解。
- Xi 2012 Theorem 1.5 在“\(N(W)\) 是 \(a\) 的上界”的假设下证明最低双边胞腔存在，并把它与 \(w_I\) 联系起来；其中元素的 \(x\cdot w_I\cdot y\) 形状正是 LeanProver [[sandwich-necessary|sandwich 命题]] 的形状。
- Lusztig 2003 §13.12 猜想每个双边胞腔都与某个有限 \(W_I\) 相交，从而双边胞腔只有有限多个。

## 常见误区

- 胞腔依赖权函数 \(L\)（见 \(B_2\) 例子），不只依赖 \((W,S)\)。
- Lusztig 的约定下，左胞腔内保持不变的是**右**下降集 \(R(w)\)。
- “最低”指在 \(\le_{LR}\) 下最小，对应 \(a\) 值最大。

## 出处

- Lusztig 2003（arXiv v2）§8.1–8.3，Lemma 8.2，Lemma 8.6，§8.7–8.8，§13.1(d)，§13.11，§13.12。
- Kazhdan–Lusztig 1979（原始定义，等参数）。
- Xi 2012 Theorem 1.5。
