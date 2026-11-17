## 陈述

**Zhou 2013, *Lusztig's a-function for Coxeter groups of rank 3*, J. Algebra 384, 169–193。** 本地为已发表版本，以下编号按该版本。Li–Shi 2019 把主定理引作“Theorem 3.1”；已发表版本中主定理是 Theorem 2.1。

- **范围**：\(|S|=3\)，等参数 \(L=\ell\)。
- **Theorem 2.1**：秩 3 Coxeter 群的 \(a\)-函数以某个有限抛物子群最长元的长度为上界。证明中设 \(W\) 不可约、无限，\(S=\{r,s,t\}\)，\(rt=tr\)，\(m_{sr}\ge m_{st}\)，分三种情形（§3、§4、§5）：(a) \(7\le m_{sr}<\infty\)，\(m_{st}=3\)；(b) \(5\le m_{sr}<\infty\)，\(4\le m_{st}<\infty\)；(c) \(m_{sr}=\infty\)，\(3\le m_{st}<\infty\)。
- 证明直接控制标准基：情形 (a) 的 Lemma 3.12 证明对所有 \(x,y,z\) 有 \(\deg f_{x,y,z}\le m_{sr}\)；情形 (b) 的 Lemma 4.7 给出界 \(\max\{m_{sr},m_{st}\}\)；情形 (c) 的 Lemma 5.12 给出界 \(m_{st}\)。再用 §1.2 的等价（[[a-function-vs-degree]]）得到 \(a\) 的界。

其余秩 3 情形由他人覆盖：有限型（\(A_3,B_3,H_3\)）平凡；仿射型（\(\widetilde A_2,\widetilde B_2,\widetilde G_2\)）由 [[lusztig-1985-affine|Lusztig 1985]] 处理；没有交换对的情形是完全图，由 [[xi-2012-complete-graph|Xi 2012]] 处理；可约情形按直积处理。这一分工是 Theorem 2.1 之后的 Remark 明确写出的（有限型、仿射型、完全图，以及所有标号都是 2 或 \(\infty\) 的情形引 Belolipetsky）。Chen–Hu 把 Zhou 2013 引为“\(L=\ell\) 时秩 3 的猜想已证”。加权秩 3 由 Gao 2022 证明（按 Chen–Hu 的列表）。

## 直观理解

秩 3 的刚性来自：无限秩 3 群中任一元素的左、右下降集至多两个元素（§2 开头，由 §1.1(c)），而两个下降生成元必生成有限二面体群，可以把它的最长元整块抽出（§1.1(d)）。证明链条为：

1. **禁止后缀**（情形 (a)，记号 \(w=(w_1)(w_2)\) 表示长度可加）：Lemma 3.1 不存在 \(w=(w_1)(st)=(w_2)(sr)\)；Corollary 3.2 不存在 \((w_1)(srs)=(w_2)(t)\)；Corollary 3.3 不存在 \((w_1)(srsr)=(w_2)(t)\)；Lemma 3.4 不存在 \((w_1)(ts)=(w_2)(r)\)。情形 (b) 中的对应结果是 Lemmas 4.1–4.3，情形 (c) 中是 Lemmas 5.1–5.4 与 Corollaries 5.5–5.6。见[[forbidden-prefix-lemmas]]。
2. **长二面体 sandwich**：Lemma 3.5 说，若 \(w\in W_{\{r,s\}}\)，\(\ell(w)\ge 6\)（\(r\notin R(w)\) 时 \(\ell(w)=5\) 也可以），且 \(r,s\notin R(x)\cup L(y)\)，则 \(xwy=(x)(w)(y)\)，并且 \(R(xwy)=R(wy)\)。情形 (b) 中对应的 Lemma 4.4 要求 \(\ell(w)\ge 4\)；情形 (c) 中 Lemma 5.7（\(w\in W_{\{r,s\}}\)，\(\ell(w)\ge4\)）与 Lemma 5.8（\(w\in W_{\{s,t\}}\)，\(\ell(w)\ge3\)）。
3. **次数引理与分情形**：Lemma 3.6 给出 \(\deg f_{xsts,y,z}\le 1\)，Lemma 3.7 给出 \(\deg f_{xtr,y,z}\le 2\)，等等；Lemma 3.12 把 \(x,y\) 写成 \(x_1w\)、\(uy_1\)（\(w,u\in W_{\{r,s\}}\)），按 \(v\in W_{\{r,s\}}\) 的长度 \(\ell(v)=0,\dots,5\) 逐一估计，\(\ell(v)\ge6\) 时用 Lemma 3.5。

## 证据与范围

### 适用范围

秩 3、等参数。Chen–Hu §5.3 用自己的方法也在秩 3 双曲型等参数时得到 \(N'(W)\le N(W)\)：相交集对应双曲平面上两两相交的直线，再由夹角间隔估计 \(|\theta_i-\theta_j|\ge\pi/N(W)\) 计数，部分细节省略。见 [[chen-hu-special-cases]]。

### 为什么不能直接推广到 Example 5.3

- Example 5.3 秩为 4。待证的 \(xw_Iy\) 位于整个秩 4 群中，\(x,y\) 一般不在任何秩 3 抛物子群里，所以不能调用秩 3 定理。
- Lemma 3.5 的证明逐一列举 \(R(\cdot)\subseteq\{r,s,t\}\) 的可能，用到“全集只有三个生成元”，不是局部引理。
- 局部的禁止后缀也用不上。3.1–3.4 要求 \(m_{rt}=2\)、\(m_{st}=3\)、\(m_{sr}\ge 7\)；4.1–4.3 要求中心 \(s\) 的两条边都 \(\ge 4\)。Example 5.3 中形状最接近的三元组 \(\{s_1,s_2,s_3\}\)（及对称的 \(\{s_1,s_2,s_4\}\)）标号为 6、3、2，是仿射 \(\widetilde G_2\)：\(m_{sr}=6<7\)，且中心 \(s_2\) 只有一条边 \(\ge 4\)。
- Example 5.3 的 \(A_3\) core 有两条 3 边，左右两侧可以经多条 braid 通道耦合，超出 Zhou 的分类。

## 在本问题中的作用

- 证明给出 \(\deg f\le N(W)\)，因此秩 3 等参数时 [[sandwich-necessary|sandwich 必要条件]]自动成立；Lemma 3.5 是该性质在困难双曲分支中的局部原型（library 笔记 `zhou-2013-rank-three.md`）。
- LeanProver 秩 4 大标号尾部中，有一类挂接外点的局部构型对应 Zhou 情形 (a)（主项目 `progress.md` 2026-10-15）。

## 出处

- Zhou 2013（J. Algebra 384）§1.1(c)(d)，§1.2，Theorem 2.1 及其后的 Remark，Lemmas 3.1–3.7，Corollaries 3.2–3.3，Lemma 3.12，Lemmas 4.1–4.4、4.7，Lemmas 5.1–5.4、5.7、5.8、5.12。
- Chen–Hu v10 §1.1 已知情形第 (4)、(8) 条，§5.3。
- Li–Shi 2019 §0（引 Zhou 的主定理为 Theorem 3.1，与已发表版本的编号不符）。
- library 笔记 `zhou-2013-rank-three.md`；主项目 `progress.md` 2026-10-15。
