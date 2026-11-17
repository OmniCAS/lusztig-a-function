## 内容

设 \(R\) 是交换环（本站中 \(R=\mathcal A=\mathbb Z[v,v^{-1}]\)）。结合 \(R\)-代数（associative algebra）\(H\) 是带有 \(R\)-双线性、结合乘法的 \(R\)-模。若 \(H\) 是以 \(\{b_i\}_{i\in I}\) 为基的自由 \(R\)-模，则

\[
b_ib_j=\sum_k c_{ij}^k\,b_k,\qquad c_{ij}^k\in R,
\]

对每对 \((i,j)\) 只有有限个 \(c_{ij}^k\ne0\)。系数 \(c_{ij}^k\) 叫结构常数（structure constants）。由双线性，结构常数决定全部乘法；结合律等价于对所有 \(i,j,l,m\)：\(\sum_kc_{ij}^kc_{kl}^m=\sum_kc_{jl}^kc_{ik}^m\)。

结构常数依赖基的选取：换一组基，结构常数随之改变。

## 直观理解

结构常数就是代数在一组坐标下的“乘法表”。凡是问乘法“有多大”（例如系数的次数）的问题，都要先说清是哪组基。

## 例子

秩 1 的 Hecke 代数（\(W=\{e,s\}\)）有基 \(T_e,T_s\)，\(T_sT_s=T_e+\xi_sT_s\)，其中 \(\xi_s=v^{L(s)}-v^{-L(s)}\)。所以 \(f_{s,s,e}=1\)、\(f_{s,s,s}=\xi_s\)。

换成 KL 基 \(c_s=T_s+v^{-L(s)}T_e\)（Lusztig 2003 §7.2 中 \(c_i=T_i+v^{-L_i}\)），直接计算得 \(c_s^2=(v^{L(s)}+v^{-L(s)})c_s\)，即 \(h_{s,s,s}=v^{L(s)}+v^{-L(s)}\)。两组基给出两族不同的结构常数，这里次数恰好都是 \(L(s)\)。

## 在本问题中的作用

- [[structure-constants-f]]：标准基结构常数 \(T_xT_y=\sum_zf_{x,y,z}T_z\)（Chen–Hu v10 式 (1.1)，Lusztig 2003 §13.1）。Chen–Hu Theorem 1.3 是关于它们的陈述。
- [[kl-structure-constants]]：\(c_xc_y=\sum_zh_{x,y,z}c_z\)，[[a-function]] 由它们定义。
- [[a-function-vs-degree]]：把 \(f\) 的次数界转移到 \(h\) 上，靠的是两组基之间的三角基变换（Lusztig 2003 §13.1(a)–(c)、Lemma 13.5）。

## 出处

- 标准代数教材。
- Lusztig 2003 §7.2、§13.1、Lemma 13.5。
- Chen–Hu v10 式 (1.1)。
