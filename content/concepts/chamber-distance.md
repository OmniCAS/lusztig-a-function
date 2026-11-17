## 陈述

（Chen–Hu Lemma 2.2）设 \(x,y\in W\)，\(s\in S\)。

1. \(xC\) 与 \(yC\) 的**距离**，即 \(\mathfrak{P}\) 中分隔二者的超平面个数，等于 \(\ell(y^{-1}x)\)。
2. 分隔 \(xC\) 与 \(xsC\) 的超平面只有一个，即 \(xH_{\alpha_s}\)。
3. 下列等价：(a) \(xs<x\)；(b) \(x\alpha_s\in\Phi^-\)；(c) \(xH_{\alpha_s}\) 分隔 \(C\) 与 \(xC\)。

## 直观理解

一句话：**长度 = 穿墙数**。证明的核心是一行计算：取 \(f\in C\)，则 \(f\) 在每个正根上取正值；对 \(\beta\in\Phi^+\)，

\[
\langle wf,\beta\rangle=\langle f,w^{-1}\beta\rangle,
\]

其符号就是 \(w^{-1}\beta\) 的符号。所以分隔 \(C\) 与 \(wC\) 的墙恰为 \(\{H_\beta:\beta\in N(w^{-1})\}\)，个数为 \(|N(w^{-1})|=\ell(w)\)（[[inversion-set]]）。由 \(W\)-不变性，\(xC\) 与 \(yC\) 的距离等于 \(C\) 与 \(y^{-1}xC\) 的距离 \(\ell(y^{-1}x)\)。(2) 是 (1) 在 \(\ell(s)=1\) 时的特例；(3) 是 [[descent-root-criterion]] 的 chamber 版本。

推论：若 \(y=s_1\cdots s_k\) 约化，令 \(\tilde{x}_j=xs_1\cdots s_j\)，则 gallery \(xC\to\tilde{x}_1C\to\cdots\to xyC\) 依次穿过墙 \(\tilde{x}_{j-1}H_{\alpha_{s_j}}\)，这 \(k\) 面墙两两不同，每面恰穿一次。

## 例子

**A₂**：gallery \(C\to sC\to stC\to stsC\) 依次穿过

\[
H_{\alpha_s},\qquad sH_{\alpha_t}=H_{\alpha_s+\alpha_t},\qquad stH_{\alpha_s}=H_{\alpha_t},
\]

（用到 \(st\alpha_s=\alpha_t\)），共 3 面墙 \(=\ell(sts)\)，正是全部根超平面。

```widget chambers
group: A2
w: sts
view: w
caption: 图：gallery \(C\to sC\to stC\to stsC\) 依次穿过的三面墙，编号 1、2、3。点别的房间看它的 gallery 与穿过的墙；加粗的是 \(wC\) 朝向 \(C\) 的墙，它们的类型正是右下降（第 3 条）。“右乘”是走一步，“左乘”是照镜子。
```

**Ã₁**：在仿射直线 \(a+b=1\) 上 chamber 是单位区间，墙是整点（见 [[chambers-tits-cone]]）。例如 \(C\leftrightarrow(0,1)\)，\(stC\leftrightarrow(-2,-1)\)，二者之间有整点 \(-1,0\) 两面墙，\(\ell(st)=2\)。

## 在本问题中的作用

这是 Chen–Hu 把 Hecke 代数翻译成几何的第一座桥。§2.3 中：沿约化字 \(y=s_1\cdots s_k\) 从 \(xC\) 走到 \(xyC\)，第 \(i_n\) 步穿过的墙记为 \(H_n\)；由本引理，\(x_1C\) 与 \(x_nC\) 在 \(H_n\) 同侧而 \(x_ns_{i_n}C\) 在另一侧（Lemma 2.14），删除条件 (1.3) 又等价于 \(H_n\) 分隔 \(x_1C\) 与 \(e_{n-1}C\)（Lemma 2.15）。这些分隔关系驱动整个归纳构造（[[chamber-path]]、[[induction-invariants]]）。

## 出处

- Chen–Hu, arXiv:2503.06432v10, Lemma 2.2；§2.3 开头关于 gallery 穿墙的讨论与 Lemma 2.14。
- Humphreys 1990, §5.6（长度的几何解释）。
