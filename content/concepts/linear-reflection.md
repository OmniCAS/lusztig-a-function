## 内容

设 \(\operatorname{B}\) 是实向量空间 \(V\) 上的 [[bilinear-form]]，\(\alpha\in V\) 满足 \(\operatorname{B}(\alpha,\alpha)=1\)。关于 \(\operatorname{B}\) 的线性反射（linear reflection）是

\[
\sigma_\alpha(v)=v-2\operatorname{B}(\alpha,v)\,\alpha .
\]

它满足：\(\sigma_\alpha(\alpha)=-\alpha\)；逐点固定超平面 \(H=\{v:\operatorname{B}(\alpha,v)=0\}\)（这是超平面，因为 \(\operatorname{B}(\alpha,\alpha)=1\ne0\)），且 \(V=\mathbb R\alpha\oplus H\)；\(\sigma_\alpha^2=\mathrm{id}\)，\(\det\sigma_\alpha=-1\)；保持 \(\operatorname{B}\)：\(\operatorname{B}(\sigma_\alpha u,\sigma_\alpha v)=\operatorname{B}(u,v)\)；\(\sigma_{-\alpha}=\sigma_\alpha\)。

在对偶空间 \(V^*\) 上，逆步作用满足 \(\langle\sigma_\alpha f,v\rangle=\langle f,\sigma_\alpha v\rangle\)。于是 \(\sigma_\alpha\) 逐点固定 \(\{f:\langle f,\alpha\rangle=0\}\)，且 \(\langle\sigma_\alpha f,\alpha\rangle=-\langle f,\alpha\rangle\)，即交换这个超平面两侧的开半空间。

## 直观理解

在欧氏平面里这就是镜面反射。一般情形下 \(\operatorname{B}\) 可以退化或不定，“反射”是相对于 \(\operatorname{B}\) 而言的：它仍把 \(\alpha\) 翻成 \(-\alpha\)、固定一个超平面，但这个超平面不一定在欧氏意义下与 \(\alpha\) 垂直。

## 例子

- \(\mathbb R^2\) 取标准内积、\(\alpha=(1,0)\)：\(\sigma_\alpha(x,y)=(-x,y)\)。
- 秩 2、\(m=3\)：\(\operatorname{B}(\alpha_s,\alpha_t)=-\tfrac12\)，于是 \(s(\alpha_t)=\alpha_t+\alpha_s=t(\alpha_s)\)。正根恰为 \(\alpha_s,\alpha_t,\alpha_s+\alpha_t\)，对应 \(S_3\) 的三个反射。
- 秩 2、\(m=\infty\)：\(\operatorname{B}(\alpha_s,\alpha_t)=-1\)，\(s(\alpha_t)=\alpha_t+2\alpha_s\)，\(ts(\alpha_t)=2\alpha_s+3\alpha_t\)，根无穷多。

## 在本问题中的作用

- [[geometric-representation]]：生成元 \(s\) 作用为 \(\sigma_{\alpha_s}\)；每个反射 \(wsw^{-1}\) 作用为 \(\sigma_{w\alpha_s}\)（Chen–Hu v10 §2.1）。
- 在 \(V^*\) 中，\(\sigma_H\) 固定 \(H\) 并交换两侧，这是 [[repair-construction]] 用 \(\sigma_n\) 翻转一部分墙的几何基础。Lemma 2.13 的证明就是计算 \(\langle\sigma_Hf,\alpha_P\rangle=\langle f,\alpha_P\rangle-2\operatorname{B}(\alpha_P,\alpha_H)\langle f,\alpha_H\rangle\) 的符号。
- 附录 B 反复使用 \(s\alpha=\alpha-2\operatorname{B}(\alpha,\alpha_s)\alpha_s\)。

## 出处

- Humphreys 1990 §5.3。
- Chen–Hu v10 §2.1 式 (2.1)、Lemma 2.13 的证明、附录 B。
