## 定义

设 \(S\) 是有限集。\(S\) 上的 Coxeter 矩阵（Coxeter matrix）是对称矩阵 \(M=(m_{st})_{s,t\in S}\)，满足

\[
m_{ss}=1,\qquad m_{st}=m_{ts}\in\{2,3,4,\dots\}\cup\{\infty\}\quad(s\ne t).
\]

\(|S|\) 叫秩（rank）。Chen–Hu 始终假设秩有限。

**Coxeter 图**（Coxeter graph）\(\Gamma(M)\)：顶点集为 \(S\)；\(s\ne t\) 之间连边当且仅当 \(m_{st}\ge3\)，边上标 \(m_{st}\)，标号 3 通常省略。于是 \(m_{st}=2\) 恰好对应“不连边”。\(\Gamma(M)\) 连通时称 \(M\)（以及对应的 Coxeter 群）不可约。

约定差异：Lusztig 2003 §1.1 在 \(m_{st}\in\{2,3,4,6,\infty\}\) 的情形改用单线、双线、三线、四线分别表示 \(m_{st}=3,4,6,\infty\)；Chen–Hu 的 Example 5.3 直接在边上写数字。

## 直观理解

\(m_{st}\) 记录 \(st\) 的阶，图只画出不交换的生成元对。Coxeter 群由矩阵完全决定；反过来，在群中 \(st\) 的阶恰为 \(m_{st}\)（Lusztig 2003 Proposition 1.3(b)），所以矩阵也由 \((W,S)\) 决定。

## 例子

- \(A_3\)：\(M=\begin{pmatrix}1&3&2\\3&1&3\\2&3&1\end{pmatrix}\)，图是路径 \(s_1 - s_2 - s_3\)。
- \(I_2(m)\)：\(M=\begin{pmatrix}1&m\\m&1\end{pmatrix}\)，一条标 \(m\) 的边；\(m=\infty\) 是无限二面体群。
- \(\widetilde A_2\)：三个非对角元都是 3，图是三角形。
- Chen–Hu Example 5.3：\(M=\begin{pmatrix}1&6&2&2\\6&1&3&3\\2&3&1&2\\2&3&2&1\end{pmatrix}\)。图以 \(s_2\) 为中心，连向 \(s_1\)（标 6）、\(s_3\)、\(s_4\)，\(s_3,s_4\) 之间无边。

## 在本问题中的作用

- 一切的输入：[[coxeter-system]] 由它定义，[[geometric-representation]] 用 \(\operatorname{B}(\alpha_s,\alpha_t)=-\cos(\pi/m_{st})\)。
- [[finite-cosine-set]]：有限秩时根内积 \(|\operatorname{B}|<1\) 的取值只有有限多种，给 Ramsey 论证提供有限颜色数。
- LeanProver 的秩 4 扫描按 \(S_4\) 作用下的同构类枚举 Coxeter 矩阵（[[rank4-class-counting]]），并按“最大有限标号”分层推进（[[rank4-frontier]]、[[large-label-tail]]）。
- 历史结果按图的形状陈述：完全图（Xi 2012）、不含标号 3（Li–Shi 2019）、直角型 \(m_{st}\in\{2,\infty\}\)（Belolipetsky）。[[forbidden-prefix-lemmas]] 只依赖少数几个生成元之间的标号。

## 常见误区

- \(m_{st}=2\) 表示 \(s,t\) 交换、图中不连边，不是“标 2 的边”；省略标号的边表示 3。
- \(m_{st}=\infty\) 表示没有关系，不是“阶很大”。

## 出处

- Björner–Brenti 2005 §1.1；Humphreys 1990 §5.1（一般 Coxeter 矩阵），第 2 章（有限型的 Coxeter 图）。
- Lusztig 2003 §1.1、Proposition 1.3、§1.11。
- Chen–Hu v10 §2.1（\(m_{st}\) 是 \(st\) 的阶）、Example 5.3。
