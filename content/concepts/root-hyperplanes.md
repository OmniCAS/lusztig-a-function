## 定义

令 \(V^*\) 为 [[geometric-representation]] \(V\) 的对偶空间，\(\langle-,-\rangle:V^*\times V\to\mathbb{R}\) 为自然配对。\(W\) 在 \(V^*\) 上的逆步（contragredient）作用由 \(\langle wf,wv\rangle=\langle f,v\rangle\) 刻画。对每个根 \(\alpha\in\Phi\)，令

\[
H_\alpha=\{f\in V^* : \langle f,\alpha\rangle=0\}.
\]

则 \(H_\alpha=H_\beta\iff\alpha=\pm\beta\)，且 \(wH_\alpha=H_{w\alpha}\)。全体**根超平面**记作

\[
\mathfrak{P}=\{H_\alpha : \alpha\in\Phi^+\}.
\]

对 \(H\in\mathfrak{P}\)，记 \(\alpha_H\) 为对应的正根、\(\sigma_H=\sigma_{\alpha_H}\) 为对应反射；\(\sigma_H\) 逐点固定 \(H\)。若 \(\langle f,\alpha_H\rangle\langle g,\alpha_H\rangle<0\)，称 \(H\) **分隔** \(f\) 与 \(g\)。

## 直观理解

\(\Phi^+\)、反射集 \(T\)、\(\mathfrak{P}\) 三者一一对应：一面镜子、它的反射、它的正法向量是同一个对象的三种写法。在 \(V^*\) 上，\(\sigma_\alpha\) 的作用是

\[
\sigma_\alpha f=f-2\langle f,\alpha\rangle\,B(\alpha,-),
\]

它固定 \(H_\alpha\)、把 \(B(\alpha,-)\in V^*\) 变为相反数，确实是关于 \(H_\alpha\) 的反射。

为什么要去 \(V^*\)？因为 \(B\) 可能退化（仿射型），这时无法把 \(V\) 与 \(V^*\) 等同；即使 \(B\) 非退化但不定（双曲型），也没有欧氏结构可用；而 chamber 用“对所有单根取正值”来定义，天然是 \(V^*\) 中的对象（[[chambers-tits-cone]]）。这些超平面在 \(V^*\) 中的位置关系由 [[convex-cone]] 的语言描述。

## 例子

取 \(V^*\) 中对偶基 \(\omega_s,\omega_t\)（\(\langle\omega_s,\alpha_t\rangle=\delta_{st}\)），写 \(f=a\,\omega_s+b\,\omega_t\)。

**A₂**：三条直线 \(H_{\alpha_s}:a=0\)，\(H_{\alpha_t}:b=0\)，\(H_{\alpha_s+\alpha_t}:a+b=0\)，过原点，把平面分成 6 个 chamber。

**Ã₁**（\(\delta=\alpha_s+\alpha_t\)）：\(H_{\alpha_s+k\delta}\) 为 \((k+1)a+kb=0\)，\(H_{\alpha_t+k\delta}\) 为 \(ka+(k+1)b=0\)。限制在仿射直线 \(a+b=1\) 上，用坐标 \(a\) 表示：

\[
H_{\alpha_s+k\delta}\leftrightarrow a=-k,\qquad H_{\alpha_t+k\delta}\leftrightarrow a=1+k\qquad(k\ge0),
\]

正好是全部整点。这就是无限二面体群作为“直线上的仿射反射群”的熟悉图像：\(s\) 是关于 \(a=0\) 的反射，\(t\) 是关于 \(a=1\) 的反射。

## 在本问题中的作用

\(\mathfrak{P}\) 是 Chen–Hu 相交集的全集：[[intersecting-set]] 是 \(\mathfrak{P}\) 的子集。删除展开中第 \(n\) 次删除对应 gallery 穿过的墙 \(H_n\in\mathfrak{P}\)（[[chamber-path]]），修复构造用反射 \(\sigma_n=\sigma_{H_n}\) 搬动墙。“分隔”一词贯穿 §2.2–§3 的所有引理。

## 常见误区

\(H_\alpha\) 在 \(V^*\) 中，不是 \(V\) 中 \(\alpha\) 的 \(B\)-正交补；两者只在 \(B\) 非退化时可以等同。

## 出处

- Chen–Hu, arXiv:2503.06432v10, §2.1（\(V^*\)、\(H_\alpha\)、\(\mathfrak{P}\)、\(\alpha_H\)、\(\sigma_H\)、“分隔”的定义）。
- Humphreys 1990, §5.13（逆步表示）。
- 项目报告 `definitions-and-theorems.md` 定义 11。
