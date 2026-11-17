## 陈述

**Li–Shi 2019, *The boundedness of a weighted Coxeter group with non-3-edge-labeling graph*, J. Algebra Appl. 18, 1950085, Theorem 6.2。**

- **假设**：\(L\) 为任意正权函数；对所有 \(s,t\in S\)，\(m_{st}\ne 3\)；且（摘要中）\(N(W):=\max\{L(w_I):\ |W_I|<\infty\}<\infty\)。\(S\) 不必有限。论文中的 \(N(W)\) 就是本站的 \(N_L(W)\)。
- **结论**：\(N_L(W)\) 是 bound，即 \(\deg f_{x,y,z}\le N_L(W)\) 对所有 \(x,y,z\) 成立；这在该图类上验证了 [[lusztig-conjecture-13-4]]。

## 直观理解

**为什么去掉标号 3 会带来刚性。** 若 \(m_{st},m_{tr}\ge 4\)，则 \(W_{\{s,t,r\}}\) 无限（§1.6(6)，由有限型分类）。因此无 3 边时，不可约有限抛物子群只有单点和 \(4\le m<\infty\) 的二面体（§3.1）。任意有限球形支撑都拆成正交的“single”与“couple”（Definition 3.2），不会出现 \(A_3\) 那样由两条 3 边连起来的块。

**证明骨架。**

1. **路径展开与归约**（Lemma 2.1，取自 Shi–Yang）：\(\deg f_{x,y,z}\) 等于单条路径停留权重的最大值。Proposition 2.6 把 \(\delta(z):=\max_{x,y}\deg f_{x,y,z}\) 归约为某个 **admissible triple** \(\Gamma=(x,w,y)\)：\(W_{N(w)}\) 有限（\(N(w)\) 为 \(w\) 的支撑），\(x\) 右侧、\(y\) 左侧的下降都与 \(N(w)\) 生成无限群（Definition 2.3），并且 \(\delta(z)=L(w)+\deg f_{x,wy,z}\)。
2. **失配目录**（Theorem 3.5）：对 admissible triple，\(xwy\ne x\cdot w\cdot y\) 当且仅当出现十种局部形状 (a)–(j) 之一。每种形状只涉及一条短链，如 \((r\text{—}t\text{—}s)\)、\((s\text{—}t\text{—}r\text{—}v)\)、\((s\text{—}t\text{—}r\text{—}v\text{—}u)\)，或一个环 \((r\text{—}t\text{—}s\text{—}r)\)。记号 \((s_1\text{—}\cdots\text{—}s_n)\) 表示相关标号都有限，且恰在相邻处 \(\ge 4\)。
3. **预算**：把落在 (a)–(j) 中的生成元集合记为 \(N(\Gamma)\)，并赋权 \(T_\Gamma\)（Definition 4.1），组织成极大链或环（Definition 4.3）。Lemma 6.1 给出 \(\max_z\deg f_{x,wy,z}\le\sum_{f\in N(\Gamma)}T_\Gamma(f)\)；Lemma 4.6(2) 与 Lemma 2.11（标号 \(\ge 4\) 的链或环上的权可以充入某个有限 \(w_U\)）给出 \(L(w)+\sum T_\Gamma\le L(w_I)\le N_L(W)\)。
4. **局部引理**：Lemmas 2.7–2.9 是只依赖三、四个生成元标号的禁止前缀，见[[forbidden-prefix-lemmas]]；Lemma 2.10 描述“左右分别可加而整体失配”时第一次碰撞的结构。

## 证据与范围

### 适用范围

任意正权、所有 \(m_{st}\ne 3\)、\(N_L(W)<\infty\)。论文 §0 列出的有限、仿射、双曲无 3 边图之外，还包括 universal（全 \(\infty\)）与 right-angled（\(m\in\{2,\infty\}\)）等类型。

### 为什么不能直接推广到 Example 5.3

- Example 5.3 有 \(m_{23}=m_{24}=3\)，正好越过核心假设。最大球形块之一 \(W_{\{s_2,s_3,s_4\}}\cong A_3\) 不能拆成 single 与 couple 的正交积，Definition 3.2 的二分法失效。
- Theorem 3.5 的 (a)–(j) 目录是在“不可约球形块秩 \(\le 2\)、标号 \(\ge 4\)”的前提下穷举的，对含 \(A_3\) 的系统不完备；Lemma 2.11 的链预算只处理标号 \(\ge 4\) 的链。
- 五篇旧文中，这篇与 Example 5.3 的目标最接近：它直接处理加权标准基，用 admissible triple 表述 sandwich 失配，并给出可程序化的局部坏形状目录。最具体的缺口是把 single/couple 目录扩充到含一个 \(A_3\) 分量，并保持递归预算 \(\le 6\)（项目报告 `historical-optimal-bounds.md`）。

## 在本问题中的作用

- 它覆盖 LeanProver 秩 4 尾部统计中“无 3 边”的行（[[literature-coverage]]）。
- Theorem 3.5 研究的正是“左右分别可加、整体失配”，与 [[sandwich-necessary|sandwich 命题]]几乎同构。
- Lemma 2.7 被用来阻断大标号尾部中一类首步抵消（主项目 `progress.md` 2026-10-15）。

## 常见误区

- “无标号 3”不是技术上偶然排除一个数字：秩 \(\ge 3\) 的不可约有限型（\(A_n,B_n,D_n,E_{6,7,8},F_4,H_3,H_4\)）都含标号 3，所以这一条件恰好排除了全部秩 \(\ge 3\) 的不可约有限块，分类因此可以闭合。
- Lemma 2.10 不是禁止前缀引理；它对任意 Coxeter 群成立，不需要标号条件。

## 出处

- Li–Shi 2019 摘要，§0，§1.3–1.6，Lemmas 2.1–2.11，Definition 2.3，Proposition 2.6，§3.1，Definition 3.2，Theorem 3.5，Corollary 3.16，Definitions 4.1、4.3，Lemma 6.1，Theorem 6.2。
- Chen–Hu v10 §1.1 已知情形第 (7) 条。
- library 笔记 `li-shi-2019-no-three.md`；项目报告 `historical-optimal-bounds.md`；主项目 `progress.md` 2026-10-15。
