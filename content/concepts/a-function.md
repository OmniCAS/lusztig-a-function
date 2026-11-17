## 定义

设 \((W,S,L)\) 有界（见[[boundedness-property]]），\(\{c_w\}\) 是 [[kl-basis|Kazhdan–Lusztig 基]]，[[kl-structure-constants|KL 结构常数]]由 \(c_xc_y=\sum_z h_{x,y,z}c_z\) 定义。Lusztig 2003 §13.6：对每个 \(z\in W\)，存在唯一整数 \(a(z)\ge 0\) 使得

1. \(h_{x,y,z}\in v^{a(z)}\mathbb Z[v^{-1}]\) 对所有 \(x,y\in W\) 成立；
2. 存在某对 \(x,y\) 使 \(h_{x,y,z}\notin v^{a(z)-1}\mathbb Z[v^{-1}]\)。

也就是 \(a(z)=\max_{x,y}\deg h_{x,y,z}\)。存在性来自 Lemma 13.5：若 \(N\) 是 bound，则所有 \(\deg h_{x,y,z}\le N\)；\(a(z)\ge 0\) 来自 \(h_{1,z,z}=1\)。首项系数记为

\[
h_{x,y,z}\equiv\gamma_{x,y,z^{-1}}\,v^{a(z)}\pmod{v^{a(z)-1}\mathbb Z[v^{-1}]},\qquad \gamma_{x,y,z^{-1}}\in\mathbb Z .
\]

由于 \(c_w\) 都是 [[bar-involution|bar]] 不变的，\(\overline{h_{x,y,z}}=h_{x,y,z}\)，所以条件 1 也可写成 \(v^{a(z)}h_{x,y,z}\in\mathbb Z[v]\)。

## 直观理解

\(a(z)\) 衡量 \(c_z\) 在所有乘积 \(c_xc_y\) 中能以多高的 \(v\)-次数出现。它是“渐近”的量：令 \(v\to\infty\) 只保留首项，就得到 \(\gamma\) 与渐近环 [[asymptotic-ring-j|J]]。它与[[cells|胞腔]]紧密相关：猜想 P4 说 \(a\) 在双边胞腔上为常数，且沿 \(\le_{LR}\) 向下增大，所以 \(a\) 越大的元素越“靠底”。

## 例子

**秩 1。** \(L(s)=a\)，\(c_s=T_s+v^{-a}T_e\)，\(c_s^2=(v^a+v^{-a})c_s\)。故 \(a(e)=0\)，\(a(s)=a\)。

**有限群**（Lusztig 2003 Prop. 13.8）：\(a(w_0)=L(w_0)\)，且 \(w\ne w_0\) 时 \(a(w)<L(w_0)\)。证明用到
\[
c_{w_0}c_{w_0}=\sum_{y\in W}v^{2L(y)-L(w_0)}\,c_{w_0}.
\]

**无限二面体**，\(L_2\ge L_1\)（§13.10）：\(a(1)=0\)，\(a(s_1)=L_1\)，\(a(s_2)=L_2\)，其余元素 \(a=L_2\)。

**\(B_2=I_2(4)\)，\(L_1=L(s_1)=1<L_2=L(s_2)=2\)**（§13.11 的一般公式取 \(m=4\)）：
\(a(s_1)=1\)；\(a(s_2)=a(s_1s_2)=a(s_2s_1)=a(s_1s_2s_1)=2\)；\(a(s_2s_1s_2)=\tfrac{4\cdot 2-2\cdot 1}{2}=3\)；\(a(w_0)=\tfrac{4(1+2)}{2}=6=L(w_0)\)。注意 \(3\) 不是任何 \(L(w_I)\)。

## 在本问题中的作用

- Lusztig 用 \(h_{x,y,z}\) 定义 \(a\)，但直接控制 KL 基很难。Lemma 13.5 说标准基的 bound 自动给出 \(a(z)\le N\)，所以 [[chen-hu-main-theorem|Chen–Hu Theorem 1.3]] 推出 \(a\le N'_L(W)\)，这就是论文标题中的“\(a\)-函数有界”。
- 有了最优界，\(a(z)\le N_L(W)\)，并且最大值恰是 \(N_L(W)\)（[[sharp-bound-theorem|最优界定理]]；在 Lean 中认证，[条目](#/lean/item/a-function)）。
- P1–P15、胞腔理论与 \(J\) 环都以 \(a\) 为基本工具。
- 反方向也成立：\(a\) 处处 \(\le c\) 推出 \(c\) 是 bound。因此 \(\max_z a(z)\) 恰好是最小 bound，Conjecture 13.4 等价于 \(\max a=N_L(W)\)。见[[a-function-vs-degree]]。

## 常见误区

- 在 Lusztig 2003 中，\(a(z)\) 只在有界前提下定义。等参数情形可以绕过：KL 正性给出 \(v^{-\ell(z)}h_{x,y,z}\in\mathbb N[v^{-1}]\)（§15.2），于是 \(a(z)\le\ell(z)\) 无需有界假设。Lusztig 1985 §2.1 的原始定义允许 \(a(w)=\infty\)。
- \(a\) 是 KL 基的量，\(f_{x,y,z}\) 是标准基的量；二者只在全局最大值上一致，逐点不必相等（例子见[[a-function-vs-degree]]）。

## 出处

- Lusztig 2003（arXiv v2）§13.1，Lemma 13.5，§13.6，Prop. 13.7–13.8，§13.10–13.11，§15.2。
- Lusztig 1985 *Cells in affine Weyl groups* §2.1（等参数原始定义）。
- Chen–Hu v10 摘要与 §1.1。
