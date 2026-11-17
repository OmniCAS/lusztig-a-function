## 内容

设 \(V^*\) 是有限维实向量空间（Chen–Hu 中是几何表示空间 \(V\) 的对偶）。

- **线性超平面**：非零线性函数的零集。Chen–Hu 中对 \(\alpha\in V\) 记 \(H_\alpha=\{f\in V^*:\langle f,\alpha\rangle=0\}\)。
- 它把 \(V^*\setminus H_\alpha\) 分成两个**开半空间** \(\{\langle f,\alpha\rangle>0\}\) 与 \(\{\langle f,\alpha\rangle<0\}\)。若 \(\langle f,\alpha\rangle\langle g,\alpha\rangle<0\)，称 \(H_\alpha\) **分隔** \(f\) 与 \(g\)；对 \(A,B\subset V^*\setminus H_\alpha\)，若 \(A\) 全在一侧、\(B\) 全在另一侧，称 \(H_\alpha\) 分隔 \(A\) 与 \(B\)。
- **凸集**：对任意 \(f,g\in A\)，线段 \([f,g]=\{\lambda f+(1-\lambda)g:0\le\lambda\le1\}\subseteq A\)。**凸锥**：非空，且 \(f,g\in A,\ \lambda,\mu>0\Rightarrow\lambda f+\mu g\in A\)。
- 凸集的交仍是凸集，凸锥的交（非空时）仍是凸锥；开半空间是凸锥；凸集的内部与闭包仍凸。
- **零点引理**（Chen–Hu Lemma 2.10）：若 \(A\) 凸，\(f_1,f_2\in A\) 且 \(\langle f_1,\alpha\rangle\langle f_2,\alpha\rangle\le0\)，则 \(H_\alpha\cap A\ne\varnothing\)。证明：在线段 \([f_1,f_2]\subseteq A\) 上用介值定理。

## 直观理解

超平面把空间切成两侧；凸性保证：同一个凸集里位于墙两侧的两点，连线必在这个集合内部穿过墙。Chen–Hu 的几何论证几乎全部是“哪面墙把哪些点分在两侧”。

## 例子

在 \(\mathbb R^2\) 中，第一象限 \(\{x>0,y>0\}\) 是两个开半空间的交，是凸锥。直线 \(x=y\)（取 \(\alpha=(1,-1)\)）分隔 \((1,2)\) 与 \((2,1)\)，连线在 \((1.5,1.5)\) 处穿过它，交点仍在象限内。反例：\(\{x>0,y>0\}\cup\{x<0,y<0\}\) 对正数倍封闭，但 \((1,1)\) 到 \((-1,-1)\) 的线段经过原点，不在集合内，所以不凸。

## 在本问题中的作用

- [[root-hyperplanes]]：\(\mathfrak P=\{H_\alpha:\alpha\in\Phi^+\}\)。
- [[chambers-tits-cone]]：基本 chamber \(C=\bigcap_s\{\langle f,\alpha_s\rangle>0\}\) 是开单纯锥；Tits 锥 \(U=\bigcup_w w\overline C\) 是许多锥的并，但它和内部 \(U^\circ\) 仍是凸锥——这是非平凡的经典事实（Chen–Hu v10 §2.1 引用）。
- [[dihedral-criterion]] 的证明把 \(f\in C\) 在有限群 \(W'\) 下的轨道取平均，平均点仍在 \(U^\circ\) 中，用的就是凸性。
- [[separation-lemmas]]（Lemmas 2.10–2.12）都由零点引理推出；[[chamber-distance]] 用分隔超平面的个数度量距离。

## 出处

- 标准凸几何教材。
- Chen–Hu v10 §2.1（“分隔”的定义与 Tits 锥的凸性）、Lemma 2.5 的证明、Lemma 2.10。
