## 陈述

记号（Chen–Hu v10 附录 B）：\(N(w)=\{\alpha\in\Phi^+:w\alpha\in\Phi^-\}\)，\(|N(w)|=\ell(w)\)（[[inversion-set]]）。对 \(\alpha,\beta\in\Phi\)，"\(\alpha\) dominates \(\beta\)"（记作 \(\alpha\operatorname{dom}\beta\)）指：对所有 \(w\in W\)，\(w\alpha\in\Phi^-\) 蕴含 \(w\beta\in\Phi^-\)。这是 \(\Phi\) 上的偏序（[[dominance-order]]；Brink–Howlett 1993，Fu 2012）。

**Lemma B.2**（三条均为引用）

1. （Fu 2012 Lemma 3.2(ii)）dominance 序是 \(W\)-不变的：若 \(\alpha\operatorname{dom}\beta\)，则对任意 \(w\in W\) 有 \(w\alpha\operatorname{dom}w\beta\)。
2. （Fu 2012 Lemma 3.2(v)）\(B(\alpha,\beta)\ge1\) 当且仅当 \(\alpha\operatorname{dom}\beta\) 或 \(\beta\operatorname{dom}\alpha\)。（论文没有写明 \(\alpha,\beta\) 的范围；附录 B 中只对正根使用。）
3. （Björner–Brenti 2005 Lemma 4.7.4）设 \(\beta\in\Phi^+\)，\(s\in S\)。则 \(\beta\operatorname{dom}\alpha_s\) 当且仅当 \(B(\beta,\alpha_s)\ge1\)。

**Lemma B.3**（论文给出证明）。若 \(w\in W\) 且 \(\alpha,\beta\in N(w)\)，则 \(B(\alpha,\beta)>-1\)。

证明：否则，存在无穷多个形如 \(\lambda\alpha+\mu\beta\)（\(\lambda,\mu\ge0\)）的正根（论文引 Björner–Brenti 2005 Proposition 4.5.4）。\(w\) 把它们都变成负根，于是它们都在 \(N(w)\) 中，与 \(N(w)\) 有限矛盾。

**推论**（论文没有单独陈述，由 Lemma B.2(2) 与 Lemma B.3 直接推出）。设 \(\mathcal{Q}\subseteq N(w)\)。则

\[
\mathcal{Q}\ \text{是 2-spherical 的}\iff\mathcal{Q}\ \text{是 dominance 反链（任意两元素不可比）}.
\]

理由：对 \(N(w)\) 中两个不同的根，Lemma B.3 给出 \(B(\alpha,\beta)>-1\)。所以 \(|B(\alpha,\beta)|<1\iff B(\alpha,\beta)<1\)，而由 Lemma B.2(2)，后者当且仅当 \(\alpha,\beta\) 不可比。

**由定义直接得到的事实.** 若 \(\alpha\in N(w)\)，\(\beta\in\Phi^+\)，且 \(\alpha\operatorname{dom}\beta\)，则 \(\beta\in N(w)\)。也就是说，\(N(w)\) 在 dominance 下是"向下封闭"的。

## 直观理解

在同一个反演集里，两根的内积不可能 \(\le-1\)：否则它们会生成无穷多个也被 \(w\) 翻转的根。于是"不是 2-spherical"只剩一种方式，即 \(B\ge1\)，而这恰好意味着两根在 dominance 下可比，一个"挡住"另一个。

所以，在 \(N(w)\) 中寻找大的 2-spherical 集，就是寻找大的 dominance 反链。

## 例子

**有限型.** \(B\) 正定，不同的正根（单位向量）满足 \(B(\alpha,\beta)<1\)。由 Lemma B.2(2)，dominance 在 \(\Phi^+\) 上是平凡的，每个 \(N(w)\) 都是反链。例如 \(A_2\) 中 \(N(w_0)=\Phi^+\)，大小为 3，是 2-spherical 的。

**无限二面体，\(w=st\).** \(N(st)=\{\alpha_t,\ t\alpha_s\}=\{\alpha_t,\ \alpha_s+2\alpha_t\}\)，而 \(B(\alpha_t,\alpha_s+2\alpha_t)=-1+2=1\)。由 Lemma B.2(3)，\(\alpha_s+2\alpha_t\operatorname{dom}\alpha_t\)。所以 \(N(st)\) 是一条链，最大的 2-spherical 子集只有一个元素。这与"无限二面体中最大相交集只有 1 面墙"一致。

## 在本问题中的作用

这两条引理是 [[appendix-b-theorem]] 证明的全部工具：

- Lemma B.3 给出下界 \(B>-1\)；
- 对 \(\alpha\in N(y)\) 与 \(\alpha_s\notin N(y)\)，Lemma B.2(3) 给出上界 \(B(\alpha,\alpha_s)<1\)；
- Lemma B.2(1)(2) 用来在传播层之间传递 dominance 关系。

推论（2-spherical \(\iff\) 反链）是 LeanProver [[dominance-antichain-filter]] 的依据。

## 常见误区

- 在 Lemma B.2(2) 中，\(B\ge1\) 对应可比；\(B\le-1\) 不对应任何 dominance 关系。Lemma B.3 正是用来排除后者的。
- 推论只在同一个 \(N(w)\) 内部成立。对一般的正根集合，2-spherical 还需要排除 \(B\le-1\)。

## 出处

- Chen–Hu v10 附录 B：dominance 的定义、Lemma B.2、Lemma B.3。
- Fu 2012（J. Algebra 366）Lemma 3.2(ii)(v)；Björner–Brenti 2005 Lemma 4.7.4、Proposition 4.5.4；Brink–Howlett 1993。
