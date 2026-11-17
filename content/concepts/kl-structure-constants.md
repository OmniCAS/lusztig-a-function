## 定义

在 [[kl-basis]] 下展开乘积：

\[
c_xc_y=\sum_{z\in W}h_{x,y,z}\,c_z,\qquad h_{x,y,z}\in\mathcal{A}.
\]

\(h_{x,y,z}\) 称为 **KL 结构常数**（Lusztig §13.1）。基本性质：

1. bar 不变：\(\overline{h_{x,y,z}}=h_{x,y,z}\)（因为 \(c_x,c_y,c_z\) 都 bar 不变）；
2. \(h_{x,y,z}\ne0\Rightarrow z\le_Rx,\ z\le_Ly\)（胞腔预序，Lusztig 13.1(d)）；
3. \(h_{x,y,z}=h_{y^{-1},x^{-1},z^{-1}}\)（13.1(e)）；
4. \(h_{x,y,z}\ne0\Rightarrow\ell(z)\le\ell(x)+\ell(y)\)（13.1(h)）；
5. 与标准基的关系：\(h_{x,y,z}=\sum_{x',y'}p_{x',x}\,p_{y',y}\,f'_{x',y',z}\)，其中 \(T_{x'}T_{y'}=\sum_zf'_{x',y',z}c_z\)（13.1(c)）。若 \(N\) 是 \(f\) 的 bound，则 \(v^{-N}h_{x,y,z}\in\mathbb{Z}[v^{-1}]\)（Lemma 13.5）。

## 直观理解

\(h_{x,y,z}\) 是 KL 基这组“好基”下的乘法表。由 bar 不变性，它的系数关于 \(v\leftrightarrow v^{-1}\) 对称，最高次数与最低次数互为相反数，所以“\(h\in v^{a}\mathbb{Z}[v^{-1}]\)”就是说 \(h\) 的次数落在 \([-a,a]\) 内。Lusztig 的 [[a-function]] 定义为：\(a(z)\) 是使 \(h_{x,y,z}\in v^{a(z)}\mathbb{Z}[v^{-1}]\) 对所有 \(x,y\) 成立的最小整数——它度量 \(z\) 能在 KL 乘法中以多高的次数出现。胞腔则由“\(c_z\) 出现在 \(c_xc_y\) 中”生成的预序定义（[[cells]]）。

## 例子

- **降长时的乘法**（Lusztig Theorem 6.6(b)）：若 \(sw<w\)，则 \(c_sc_w=(v^{L(s)}+v^{-L(s)})c_w\)。特别地 \(c_sc_s=(v^{L(s)}+v^{-L(s)})c_s\)，\(h_{s,s,s}=v^{L(s)}+v^{-L(s)}\)，于是 \(a(s)\ge L(s)\)。
- **A₂**（等参数）：\(c_sc_t=c_{st}\)；而
\[
c_{st}c_s=c_{sts}+c_s ,
\]
可由 \(c_{st}c_s=(T_{st}+v^{-1}T_s+v^{-1}T_t+v^{-2})(T_s+v^{-1})\) 展开后减去 \(c_{sts}\) 验证。故 \(h_{st,s,sts}=h_{st,s,s}=1\)。
- **有限型最长元**（Lusztig 13.8 的证明）：\(c_{w_0}c_{w_0}=\big(\sum_{y\in W}v^{-L(w_0)+2L(y)}\big)c_{w_0}\)。A₂ 中 \(h_{w_0,w_0,w_0}=v^3+2v+2v^{-1}+v^{-3}\)，最高次数 \(3=\ell(w_0)\)，与 \(a(w_0)=L(w_0)\) 一致。

## 在本问题中的作用

\(a\)-函数、胞腔、P1–P15 与渐近环 \(J\) 都建立在 \(h_{x,y,z}\) 上，而它们的良定义需要 \(h\) 的次数有统一上界。性质 5 说明这可以从标准基结构常数的 bound 得到，所以 Chen–Hu 对 \(f_{x,y,z}\) 的一致有界性推出 \(a\)-函数有界（[[a-function-vs-degree]]、[[chen-hu-main-theorem]]）。

## 常见误区

- \(h\) 的次数界与 \(f\) 的次数界不是同一个命题：\(f\) 的 bound 推出 \(h\) 的 bound，反方向一般需要额外论证（见 [[bound-hierarchy]]）。
- 不等参数时 \(h\) 的首项系数可以为负：Lusztig §13.11 中，B₂ 型且 \(L(s_2)>L(s_1)\) 时 \(h_{x,x,x}\)（\(x=s_2s_1s_2\)）的首项为 \(-v^{2L(s_2)-L(s_1)}\)。等参数时 \(h\) 的系数非负（KL 正性的推论）。

## 出处

- Lusztig 2003, §13.1(c)(d)(e)(h)、Lemma 13.5、§13.6（\(a\)-函数）、Theorem 6.6、Proposition 13.8 的证明、§13.11。
- Kazhdan–Lusztig, Invent. Math. 53 (1979)。
- 项目报告 `definitions-and-theorems.md` 定义 7。
