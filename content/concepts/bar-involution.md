## 定义

在 \(\mathcal{A}=\mathbb{Z}[v,v^{-1}]\) 上记 \(\bar{\ }\) 为环对合 \(v^n\mapsto v^{-n}\)。Lusztig Lemma 4.2：存在唯一的环同态 \(\bar{\ }:\mathcal{H}\to\mathcal{H}\)，它关于 \(\mathcal{A}\) 上的 \(\bar{\ }\) 半线性，即

\[
\overline{\textstyle\sum_w a_wT_w}=\sum_w\bar a_w\,\overline{T_w},
\]

并满足 \(\overline{T_s}=T_s^{-1}\)（\(s\in S\)）。它是对合，且 \(\overline{T_w}=T_{w^{-1}}^{-1}\)。这就是 [[hecke-algebra]] 的 **bar 对合**。

写 \(\overline{T_w}=\sum_y\overline{r_{y,w}}\,T_y\)（共轭在系数上，见 [[r-polynomials]]），则 \(r_{w,w}=1\)，且 \(r_{y,w}\ne0\) 仅当 \(y\le w\)（[[bruhat-order]]，Lusztig 4.3、4.7）。

## 直观理解

定义良好的原因：二次关系 \((T_s-v_s)(T_s+v_s^{-1})=0\)（\(v_s=v^{L(s)}\)）在“\(T_s\mapsto T_s^{-1}\)、\(v\mapsto v^{-1}\)”下变成 \((T_s^{-1}-v_s^{-1})(T_s^{-1}+v_s)=0\)，仍然成立；辫子关系同样保持。

bar 对合是 \(\mathcal{H}\) 的“自对偶”。标准基 \(T_w\) 不是 bar 不变的：\(\overline{T_s}=T_s-\xi_s\) 多出一项。KL 基正是在“bar 不变”与“尽量接近 \(T_w\)”两个要求之间取得唯一平衡的基（[[kl-basis]]）。

注意 \(\overline{\xi_s}=v^{-L(s)}-v^{L(s)}=-\xi_s\)，所以标准基结构常数 \(f_{x,y,z}\) 一般不是 bar 不变的；而 KL 结构常数 \(h_{x,y,z}\) 是 bar 不变的（[[kl-structure-constants]]）。

## 例子

- \(\overline{T_s}=T_s^{-1}=T_s-\xi_s=T_s-v^{L(s)}+v^{-L(s)}\)。验证对合：\(\overline{T_s-\xi_s}=T_s-\xi_s-\overline{\xi_s}=T_s\)。
- \(c_s=T_s+v^{-L(s)}\) 是 bar 不变的：\(\overline{c_s}=T_s-v^{L(s)}+v^{-L(s)}+v^{L(s)}=c_s\)。
- 任意秩 2，\(\overline{T_{st}}=\overline{T_s}\,\overline{T_t}=(T_s-\xi_s)(T_t-\xi_t)=T_{st}-\xi_tT_s-\xi_sT_t+\xi_s\xi_t\)，只含 \(y\le st\) 的项，与 \(r_{y,w}\) 的三角性一致。

## 在本问题中的作用

它是定义 KL 基的必要工具，进而定义 KL 结构常数、\(a\)-函数与胞腔（[[a-function]]、[[cells]]）。Chen–Hu 的证明本身只在标准基上工作，不使用 bar 对合；bar 对合出现在“标准基的 bound 推出 \(a\)-函数有界”这一步（[[a-function-vs-degree]]）。

## 常见误区

- bar 是**环同态**而非 \(\mathcal{A}\)-线性映射：它同时把系数中的 \(v\) 换成 \(v^{-1}\)。
- \(\overline{T_w}=T_{w^{-1}}^{-1}\)，不是 \(T_w^{-1}\)；不过 \(T_{w^{-1}}^{-1}=T_{s_1}^{-1}\cdots T_{s_q}^{-1}\)（\(w=s_1\cdots s_q\)），逐字母取逆即可。
- 它与反自同构 \(T_w\mapsto T_{w^{-1}}\) 不同，二者可交换（Lusztig 4.9）。

## 出处

- Lusztig 2003, §4.1、Lemma 4.2、§4.3、§4.7、§4.9。
- Kazhdan–Lusztig, Invent. Math. 53 (1979)（\(q\)-记号下的对合）。
