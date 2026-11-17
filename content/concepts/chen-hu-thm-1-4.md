## 陈述

**Theorem 1.4**（Chen–Hu v10）。设 \(x,y\in W\)，\(y=s_1s_2\cdots s_k\) 是约化表达式。设 \(1\le i_1<i_2<\cdots<i_p\le k\)，且 (1.3) 对所有 \(n=1,2,\dots,p\) 成立（即 \(I=(i_1,\dots,i_p)\) 是[[deletion-sequence|允许的删除序列]]）。则存在[[intersecting-set|相交集]] \(\mathfrak{Q}\subseteq\mathfrak{P}\)，使 \(|\mathfrak{Q}|=p\)。

论文特别指出：Theorem 1.4 的陈述以及相交集的定义都与权函数 \(L\) 无关。

证明见 §3：Theorem 3.1 用五个不变量 \(\mathbf{C},\mathbf{I},\mathbf{H},\mathbf{S},\mathbf{U}\) 逐步构造 \(\mathfrak{Q}_1,\dots,\mathfrak{Q}_p\)，取 \(\mathfrak{Q}=\mathfrak{Q}_p\)（[[induction-invariants]]）。

## 直观理解

一句话：**每次降长删除都对应一面墙，而且这些墙可以选成在 Tits 锥内两两相交。**

第 \(n\) 次删除对应 gallery 穿过的墙 \(H_n\)。[[chamber-path]] 把降长条件 (1.3) 翻译成"\(H_n\) 分隔 \(x_1C\) 与 \(e_{n-1}C\)"。但 \(H_1,\dots,H_p\) 本身不一定两两相交，所以论文在每一步加入 \(H_n\) 的同时，把会破坏单侧性的旧墙关于 \(H_n\) 反射（[[repair-construction]]）。整个构造能闭合，关键在 [[prop-3-11]]。

由 \(\mathbf{S}(p)\) 与 §2.3 还可以直接读出 \(\mathfrak{Q}\) 的位置：\(\mathfrak{Q}\) 的每面墙都分隔 \(x_1C\) 与 \(x_ps_{i_p}C\)，因此都是 gallery 在第 \(i_1\) 步到第 \(i_p\) 步之间穿过的墙，即这 \(i_p-i_1+1\) 面墙中的 \(p\) 面。修复只是在这些墙中重新挑选。

## 例子

- **\(A_2\)，\(x=y=w_0\)，\(I=\{1,2,3\}\).** 构造中没有墙被翻，\(\mathfrak{Q}=\{H_{\alpha_t},H_{\alpha_s+\alpha_t},H_{\alpha_s}\}\)，大小 \(3=p\)（[[induction-invariants]]）。
- **仿射 \(\widetilde A_2\)，\(x=rsrtr\)，\(y=trtst\)，\(I=(1,3,5)\).** \(H_1\) 与 \(H_3\) 平行，\(\{H_1,H_2,H_3\}\) 不是相交集；构造给出 \(\mathfrak{Q}=\{H_{\delta+\alpha_r+\alpha_s},H_{\delta+\alpha_r},H_{\delta-\alpha_s}\}\)。其中 \(H_{\delta+\alpha_r+\alpha_s}\) 是 gallery 在未删除的第 2 步穿过的墙（[[repair-construction]] 例子 1，由本页直接计算）。

## 在本问题中的作用

这是从代数到几何的桥梁。

- 与 [[chen-hu-thm-1-5]] 合起来得到 \(p\le N'(W)\)；再经 [[deletion-sequence]] 中的次数估计得到 \(\deg f_{x,y,z}\le N'(W)L_m\)，即 [[chen-hu-main-theorem]]。
- 附录 B 用 2-spherical 根集重述了它，并把相交集定位在 \(N(y)\cap N(z)\) 中（[[appendix-b-theorem]]）。

## 常见误区

- **只有一个方向.** 定理说"删除序列 \(\Rightarrow\) 相交集"，不说每个相交集都来自删除序列。[[example-5-3]] 中有大小为 7 的相交集；而 LeanProver 的有限状态证书（[[example-5-3-certificate]]）证明该例中任意展开路径至多删除 6 次。所以大小为 7 的相交集不是任何 \(\mathfrak{Q}_p\)。
- **\(\mathfrak{Q}\) 一般不是 \(\{H_1,\dots,H_p\}\).** 即使后者恰好是相交集，构造也可能翻墙（[[repair-construction]] 例子 2）。
- **与权无关.** 权函数只通过 \(\deg\xi_I=\sum_nL(s_{i_n})\) 进入次数估计；把 \(p\) 统一乘以 \(L_m\) 是 \(N'_L(W)\) 不最优的来源之一。
- **\(\mathfrak{Q}\) 不是 \((x,y,z)\) 的不变量.** 它依赖于约化式和删除序列的选取。

## 出处

- Chen–Hu v10 Theorem 1.4、§1.2（归约）、Theorem 3.1 与 §3（证明）。
- Chen–Hu v10 附录 B Theorem B.1（审稿人给出的改写）。
- 项目报告 proof-strategy.md §2–6、example-5.3-finite-state-proof.md。
