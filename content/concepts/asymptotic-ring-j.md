## 定义

Lusztig 2003 §18.1 假设 \((W,S,L)\) 有界，并且 [[lusztig-p1-p15|P1–P15]] 成立；§18.3 令 \(J\) 为以 \(\{t_w\}_{w\in W}\) 为基的自由阿贝尔群，定义

\[
t_xt_y=\sum_{z\in W}\gamma_{x,y,z^{-1}}\,t_z ,
\]

其中 \(\gamma_{x,y,z^{-1}}\in\mathbb Z\) 是 \(h_{x,y,z}\) 在 \(v^{a(z)}\) 处的首项系数（见[[a-function]]）。和式有限，因为 \(\gamma_{x,y,z^{-1}}\ne 0\Rightarrow h_{x,y,z}\ne 0\)。

- **结合律**（§18.3）：由 P8、P4，要验证的恒等式两边只在 \(a(x)=a(y)=a(u)=a(u')\) 时可能非零；此时比较 \((c_xc_y)c_u=c_x(c_yc_u)\) 两边 \(v^{2a}\) 的系数即得。
- **单位元**：若 \(\mathcal D\) 有限，\(\sum_{d\in\mathcal D}n_dt_d\) 是单位元（\(n_d=\pm1\) 见 P5）；\(W\) tame（有限或仿射）时 \(\mathcal D\) 有限（Theorem 18.2）。否则只有“广义单位”\(\{t_d\}\)。
- 对交换环 \(A\)，令 \(J_A=A\otimes J\)。

## 直观理解

\(J\) 是 Hecke 代数“只保留首项”的极限：把 \(c_xc_y\) 中每个 \(c_z\) 的系数换成它在最高可能次数 \(v^{a(z)}\) 处的整数系数。由 P8，\(\gamma_{x,y,z}\ne 0\) 时 \(x,y,z\) 落在同一个双边[[cells|胞腔]]中，所以不同双边胞腔对应的部分彼此相乘为零，\(J\) 按双边胞腔分解成理想的直和。在 \(\mathcal D\) 有限的假设下（§18.8 起），Lusztig 2003 Theorem 18.9 构造了带 1 的 \(\mathcal A\)-代数同态 \(\phi:\mathcal H\to J_{\mathcal A}\)，用来比较两者的表示。

## 例子

**秩 1**，\(L(s)=a>0\)。\(h_{1,1,1}=1\)，\(h_{1,s,s}=h_{s,1,s}=1\)，\(h_{s,s,s}=v^a+v^{-a}\)，\(h_{s,s,1}=0\)；\(a(1)=0\)，\(a(s)=a\)。于是 \(\gamma_{1,1,1}=1\)，\(\gamma_{s,s,s}=1\)，而 \(\gamma_{1,s,s}=0\)（\(h_{1,s,s}=1\) 在 \(v^a\) 处系数为 0）。得到
\[
t_1^2=t_1,\qquad t_s^2=t_s,\qquad t_1t_s=t_st_1=0,
\]
即 \(J\cong\mathbb Z\times\mathbb Z\)，单位元 \(t_1+t_s\)（\(\mathcal D=\{1,s\}\)，\(n_1=n_s=1\)）。

**\(I_2(m)\) 的胞腔 \(\{w_0\}\)。** \(h_{w_0,w_0,w_0}=\sum_{y}v^{2L(y)-L(w_0)}\) 的首项系数为 1，所以 \(t_{w_0}^2=t_{w_0}\)。

## 在本问题中的作用

P1–P15 在 \(J\) 里各有用处：P2、P3、P5、P7 给出单位元 \(\sum_{d\in\mathcal D}n_dt_d\)，P8 给出按双边胞腔的分解，P15 给出 \(H\) 与 \(J\) 的作用之间的交换关系。这些推导写在 [P1–P15 在说什么](#/p1-p15-guide) 里；P1–P15 在 Lean 里只有陈述，没有证明。

- \(J\) 是需要有界性的主要理由之一。Lusztig 2020 在 Problem (b)（存在某个 bound）之后接着提出 Problem (c)：证明上述乘法是结合的（一般无单位元）；他指出 \(W\) 为 Weyl 群或仿射 Weyl 群且 \(L=\ell\) 时 (c) 已知且 \(J\) 有单位元。
- [[chen-hu-main-theorem|Chen–Hu Theorem 1.3]] 使 \(a\) 与 \(\gamma\) 对所有有限秩正权 Coxeter 群都有定义。等参数时再结合 Lusztig 2003 §15（有界假设下 P1–P15 成立），\(J\) 是结合环；这是两条已证结果的直接组合，论文引言只写了“\(J\) 的定义需要有界与 P1–P15”。不等参数的一般情形，结合律仍依赖未证的 P1–P15。
- Xi 2012 §1.7 在“\(a\) 以某个 \(\ell(w_0)\) 为界”的假设下，用 \(\Omega=\{a=\ell(w_0)\}\)（含于最低双边胞腔；两者相等是 Xi §1.8 的猜测）定义了结合环 \(J_\Omega\)，并指出它一般无单位元，因为 \(\Omega\) 往往含无限多个左胞腔。见[[lowest-two-sided-cell]]。

## 常见误区

- 只有有界性时可以写出 \(\gamma\) 和上面的乘法表，但结合律需要 P1–P15（至少 P4、P8）。
- 下标约定：\(t_xt_y\) 中 \(t_z\) 的系数是 \(\gamma_{x,y,z^{-1}}\)，不是 \(\gamma_{x,y,z}\)；P7 的循环对称 \(\gamma_{x,y,z}=\gamma_{y,z,x}\) 是在这个约定下陈述的。

## 出处

- Lusztig 2003（arXiv v2）§13.6(c)，Conjectures 14.2（P4、P5、P7、P8），§18.1–18.3，Theorem 18.2，§18.9。
- Lusztig 2020（arXiv:2006.08535）§2 Problems (b)(c)。
- Chen–Hu v10 §1.1，“instances” 第 (3) 条。
- Xi 2012 §1.7。
