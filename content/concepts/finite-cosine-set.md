## 陈述

（Chen–Hu Lemma 2.6）若 \(|S|<\infty\)，则

\[
\mathcal{C}ol=\{c\in\mathbb{R} : |c|<1,\ c=B(\alpha,\beta)\ \text{对某些}\ \alpha,\beta\in\Phi^+\}
\]

是有限集。

论文的证明：任一正根 \(\alpha\) 都可写成 \(\alpha=w^{-1}\alpha_s\)（[[root-system]] 的定义），于是 \(B(\alpha,\beta)=B(\alpha_s,w\beta)\)；而 Björner–Brenti Proposition 4.5.5 断言 \(\{B(\alpha_s,\gamma): s\in S,\ \gamma\in\Phi,\ |B(\alpha_s,\gamma)|<1\}\) 在 \(|S|\) 有限时有限。

## 直观理解

\(|B(\alpha,\beta)|<1\) 意味着 \(\sigma_\alpha,\sigma_\beta\) 生成有限二面体群（[[dihedral-criterion]]），而有限秩 Coxeter 群里的有限二面体子群“不能太大”。下面是一种可以从 Chen–Hu §2.1 本身读出的理解（不是论文的证明路线）：

1. Lemma 2.5 的平均论证给出一点 \(\bar f\in U^\circ\) 被 \(\sigma_\alpha,\sigma_\beta\) 固定；
2. \(\bar f\) 落在某个面 \(wC_I\) 上，其稳定子为 \(wW_Iw^{-1}\)，由 [[finite-stabilizer]] 知 \(W_I\) 有限；
3. 所以 \(\langle\sigma_\alpha,\sigma_\beta\rangle\) 的阶 \(2m'\) 不超过 \(M=\max\{|W_I| : I\ \text{球形}\}\)；
4. 在 \(B\) 正定的平面上，阶 \(2m'\) 的二面体群的镜面等间隔 \(\pi/m'\)，故 \(B(\alpha,\beta)=\pm\cos(k\pi/m')\)。

于是 \(\mathcal{C}ol\subseteq\{\pm\cos(k\pi/n): n\le M/2,\ 0<k<n\}\)，有限。

## 例子

- **A₂**：\(B(\alpha_s,\alpha_t)=-\tfrac12\)，\(B(\alpha_s,\alpha_s+\alpha_t)=B(\alpha_t,\alpha_s+\alpha_t)=\tfrac12\)，所以 \(\mathcal{C}ol=\{\pm\tfrac12\}\)。
- **I₂(m)**：\(\mathcal{C}ol=\{\cos(d\pi/m): 1\le d\le m-1\}\)，共 \(m-1\) 个值。
- **Ã₁**：所有不同正根对都有 \(|B|=1\)，\(\mathcal{C}ol=\varnothing\)。
- **Ã₂**：正根形如 \(\pm\alpha+k\delta\)（\(\alpha\) 为 A₂ 的根），\(B(\pm\alpha+k\delta,\pm\beta+j\delta)=\pm B(\alpha,\beta)\)，所以 \(\mathcal{C}ol=\{\pm\tfrac12\}\)，尽管 \(\Phi^+\) 无限。
- **Example 5.3**：论文算得 \(B(\alpha_1,\beta_i)\in\{0,-\tfrac{\sqrt3}{2}\}\)（\(\beta_i\) 为 A₃ 子系统的正根）。

## 在本问题中的作用

它为 Ramsey 定理提供**有限的颜色数** \(m=|\mathcal{C}ol|\)：把相交集看成完全图，边 \(\{P,Q\}\) 染上颜色 \(B(\alpha_P,\alpha_Q)\in\mathcal{C}ol\)。Theorem 1.5 的界 \(|\mathfrak{Q}|<R(r+2;m)\) 中的 \(m\) 就是它（[[ramsey-gram]]、[[chen-hu-thm-1-5]]）。没有有限性，Ramsey 论证无从开始。

## 常见误区

- \(\mathcal{C}ol\) 包含负值；它不是“余弦 \(\cos(\pi/m_{st})\)”的集合，而是所有正根对的内积中落在 \((-1,1)\) 的那些。
- 有限秩不可省略；秩无限时 \(m_{st}\) 可以无界，余弦值可以无限多。
- \(\mathcal{C}ol\) 有限不等于相交集有界——后者还需要 Gram 矩阵的秩论证。

## 出处

- Chen–Hu, arXiv:2503.06432v10, Lemma 2.6 及其证明；§4（颜色集 \(\mathcal{C}ol\) 的使用）；Example 5.3。
- Björner–Brenti 2005, Proposition 4.5.5（Chen–Hu 引用）。
- 上面“直观理解”中的论证用到 Chen–Hu v10 §2.1 的面稳定子描述、Lemma 2.3、Lemma 2.5 的证明。
