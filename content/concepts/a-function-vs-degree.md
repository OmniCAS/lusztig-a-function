## 陈述

设 \((W,S,L)\) 是正权 Coxeter 系统，\(c\ge 0\) 为整数。以下两条等价：

1. \(c\) 是 bound：对所有 \(x,y,z\)，\(\deg f_{x,y,z}\le c\)；
2. 对所有 \(x,y,z\)，\(\deg h_{x,y,z}\le c\)。

当 \((W,S,L)\) 有界时，条件 2 就是“对所有 \(z\)，[[a-function|\(a(z)\)]]\(\le c\)”。因此

\[
\max_{z\in W}a(z)=\min\{N:\ N\text{ 是 bound}\}=\max_{x,y,z}\deg f_{x,y,z}.
\]

Shi–Yang 2016 把它写成 \(a(W)=b(W)\)。

两个方向的文献位置与假设不同：

- **1 ⇒ 2**：Lusztig 2003 Lemma 13.5，对任意 \(W\) 与 \(L(s)>0\) 成立。这是 Chen–Hu 从 Theorem 1.3 得到“\(a\)-函数有界”所用的方向。
- **2 ⇒ 1**：Xi 2012 §1.4(a) 与 Zhou 2013 §1.2 都写作“\(a\)-函数以常数 \(c\) 为界当且仅当对所有 \(w,u,v\) 有 \(\deg f_{w,u,v}\le c\)”，标注为已知（引 Lusztig 1987，即 *Cells in affine Weyl groups II*），Xi 还说“easy to verify”；两文都没有写出证明，且都只在等参数 \(L=\ell\) 下工作。加权情形中，Shi–Yang 2016 式 (3.2.1) 引 Shi–Yang 2015 Lemma 2.1 得到 \(a(W)=b(W)\)；后者本地无原文，未核实。下面的推理对任意正权都成立。

## 直观理解

两组基互为“上三角、非对角元在 \(v^{-1}\mathbb Z[v^{-1}]\) 中”的变换：

\[
c_x=\sum_{x'\le x}p_{x',x}T_{x'},\qquad T_x=\sum_{x'\le x}q'_{x',x}c_{x'},
\]

其中 \(p_{x,x}=q'_{x,x}=1\)，其余 \(p,q'\in v^{-1}\mathbb Z[v^{-1}]\)。乘以 \(\mathbb Z[v^{-1}]\) 中的元素不会抬高最高次数。记 \(T_xT_y=\sum_z f'_{x,y,z}c_z\)，Lusztig 2003 §13.1 给出（各式都是有限和）

\[
f_{x,y,z}=\sum_u p_{z,u}f'_{x,y,u},\qquad f'_{x,y,z}=\sum_u q'_{z,u}f_{x,y,u},\qquad h_{x,y,z}=\sum_{x',y'}p_{x',x}p_{y',y}f'_{x',y',z}.
\]

- 若所有 \(f\) 的次数 \(\le c\)，由第二式 \(f'\) 也是，再由第三式 \(h\) 也是（Lemma 13.5）。
- 反过来，把 \(T_x,T_y\) 按 \(c\) 基展开得 \(f'_{x,y,z}=\sum_{x',y'}q'_{x',x}q'_{y',y}h_{x',y',z}\)；若所有 \(h\) 次数 \(\le c\)，则 \(f'\) 也是，再由第一式 \(f\) 也是。

所以“次数界”只是同一个量在两组基下的读法，常数原样传递。这就是 Xi 所说“easy to verify”的标准补全。

## 例子

\(B_2=I_2(4)\)，\(L(s_1)=1\)，\(L(s_2)=2\)，\(L(w_0)=6\)。

- 全局：\(\max\deg f=6\)，由 \(f_{w_0,w_0,w_0}\) 达到（[[nlw-lower-bound]]）；\(\max a=a(w_0)=6\)（Lusztig 2003 §13.11）。两者相等，符合陈述。
- 逐点：有限群中 \(\max_{x,y}\deg f_{x,y,z}=L(z)\)（上界见[[naive-degree-bound]]，等号由 \(\deg f_{w_0,w_0,z}=L(z)\) 给出，Li–Shi 2019 Lemma 2.1(3)）。于是对 \(z=s_2s_1s_2\)，标准基一侧是 \(L(z)=5\)，而 \(a(z)=3\)。所以等价只对全局最大值成立，不能逐个 \(z\) 比较。

## 在本问题中的作用

- Chen–Hu 只证明标准基的 bound（层级 B），由 1 ⇒ 2 立得 \(a\) 有界（层级 A）。见[[bound-hierarchy]]。
- 两个方向都在 Lean 中认证（Lusztig 2003 Lemma 13.5 及其逆命题，[条目](#/lean/item/kl-lemma-13-5)）；结合[[sharp-bound-theorem|最优界定理]]得到 \(\max_za(z)=N_L(W)\)。
- Xi 与 Zhou 的定理按 \(a\)-函数陈述，证明却都是直接控制 \(\deg f\)（Xi §2.9 证 \(\deg f_{x,y,z}\le a_0\)，Zhou Lemma 3.12 证 \(\deg f_{x,y,z}\le m_{sr}\)），再用 2 ⇔ 1 翻译。因此这些文献实际给出的是标准基最优界，可以接着用 \(T_{w_I}^2\) 推出 [[sandwich-necessary|sandwich 必要条件]]。
- 结合 \(N_L(W)\) 是下界，[[lusztig-conjecture-13-4]] 等价于 \(\max_z a(z)=N_L(W)\)；等参数时这就是 Xi 1994 Question 1.13(iv)。

## 常见误区

- 不要把“\(a\) 有界”当成比“标准基有界”更弱的命题：两者等价，且常数相同。
- Xi、Zhou 中的 \(\tilde T_w=q^{-\ell(w)/2}T_w\)、次数按 \(q^{1/2}\) 计，与 Lusztig 2003 取 \(v=q^{1/2}\)、\(L=\ell\) 的约定一致，不影响陈述。

## 出处

- Lusztig 2003（arXiv v2）§13.1(a)–(c)，Lemma 13.5，§13.6，§13.11。
- Xi 2012（arXiv:1106.2424v1）§1.4(a)、§2.9；Zhou 2013（J. Algebra 384）§1.2、Lemma 3.12。
- Shi–Yang 2016 式 (3.2.1)（引 Shi–Yang 2015 Lemma 2.1，未核实原文）。
- Li–Shi 2019 Lemma 2.1(2)–(3)。
- 主项目 `progress.md` 2026-10-15 条目（Xi §1.4(a)、Zhou §1.2 的重读记录）。
