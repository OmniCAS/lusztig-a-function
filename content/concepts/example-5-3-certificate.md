## 内容

[[example-5-3]] 的 Coxeter 矩阵是
\[
\begin{pmatrix}1&6&2&2\\6&1&3&3\\2&3&1&2\\2&3&2&1\end{pmatrix}.
\]
因为 \(m_{23}=m_{24}=3\) 是奇数，任何权函数都满足 \(L(s_2)=L(s_3)=L(s_4)\)；\(m_{12}=6\) 是偶数，\(L(s_1)\) 可以不同。所以全部正权函数恰好是
\[
L(s_1)=a,\qquad L(s_2)=L(s_3)=L(s_4)=b\qquad(a,b>0).
\]
候选界来自两个最大的有限抛物子群：\(\{s_1,s_2\}\cong I_2(6)\) 的最长元有 3 个 \(s_1\)、3 个 \(s_2\)，权长度 \(3a+3b\)；\(\{s_2,s_3,s_4\}\cong A_3\) 的最长元有 6 个字母，权长度 \(6b\)。其余球形子集都更短（例如 \(\{s_2,s_3\}\cong A_2\)、\(\{s_1,s_3,s_4\}\cong A_1^3\)），而 \(\{s_1,s_2,s_3\}\) 的标号 \((6,3,2)\) 是仿射 \(\widetilde G_2\)，无限。所以 \(N_L(W)=\max\{3a+3b,\,6b\}\)。

**结果（LeanProver 证书）。** 对所有 \(x,y,z\in W\) 与所有正权 \((a,b)\)，
\[
\deg_v f_{x,y,z}\le\max\{3a+3b,\,6b\}=N_L(W).
\]
因此 Lusztig 的 Conjecture 13.4 在 Example 5.3 上成立。等参数 \(a=b=1\) 时界为 6，并且被 [[nlw-lower-bound]] 达到。

### A 与 B 是什么

按 [[deletion-expansion]]，固定 \(y\) 的约化字，逐字母右乘；每遇到降长，可以选择“停留”（删除该字母，得到因子 \(v^{L(s)}-v^{-L(s)}\)）或“移动”。一条删除路径的权重是所有停留字母的权之和。记

- \(A\)＝路径中在字母 \(s_1\) 处停留的次数；
- \(B\)＝在 \(s_2,s_3,s_4\) 处停留的次数。

路径权重就是 \(Aa+Bb\)。证书证明：**对每一条删除路径，\(A+B\le6\) 且 \(A\le3\)。**

### 如何推出次数界

各路径首项系数都是 \(+1\)，不会相消，所以 \(\deg_v f_{x,y,z}\) 等于到达 \(z\) 的路径的最大权重。

- 若 \(a\ge b\)：\(Aa+Bb=A(a-b)+(A+B)b\le3(a-b)+6b=3a+3b\)。
- 若 \(a\le b\)：\(Aa+Bb\le(A+B)b\le6b\)。

两种情形合起来就是 \(\le\max\{3a+3b,6b\}\)。

### 证书怎样控制无穷多条路径

1. 在 \(\mathbb Q(\sqrt3)\) 中精确计算 Brink–Howlett 的 elementary roots，共 23 个。元素 \(w\) 的状态取为 \(N(w)\) 中的 elementary roots；可达状态 174 个，约化字的升长转移 408 条。\(s\) 是不是 \(w\) 的右下降可以直接从状态读出（看 \(\alpha_s\) 是否在其中）。
2. 构造 Hecke 删除积图：状态是一对 \((p,q)\)，其中 \(p\) 是 \(y\) 已读前缀的状态（保证 \(y\) 的字约化），\(q\) 是当前元素的状态。读入字母 \(s\) 时，若 \(s\) 对 \(q\) 升长，两边同时前进；若降长，或者停留（\(q\) 不变，记权 1），或者移动到每个能经 \(s\) 走到 \(q\) 的前驱状态。最后这一步是健全的过近似：真实路径都能在图中找到对应。积图有 \(174^2=30{,}276\) 个状态、112,744 条边。
3. 给出两组 max-plus 势函数 \(\varphi\)：对每条权为 \(c\) 的边 \(u\to u'\) 都有 \(\varphi(u)\ge c+\varphi(u')\)，于是从 \(u\) 出发的任何路径总权重不超过 \(\varphi(u)\)。第一组按“每次停留计 1”算，初始状态上的最大值是 6；第二组只给 \(s_1\) 停留计 1，最大值是 3。这就是 \(A+B\le6\)、\(A\le3\)。

## 直观理解

群是无限的，但决定“下一个字母是否降长”的信息只有有限多种局部状态。于是“无穷多个乘积的最大次数”变成有限加权图上的最长路问题；势函数就是“图中没有能无限累积停留的回路，且从任何起点最多停留 6 次”的证书，可以逐边检查。

## 证据与范围

- 覆盖这一个 Coxeter 群的全部 \(x,y,z\)、全部词长、全部正权函数。这是计算机辅助证明，不是截断实验。
- 生成器 `finite_state_bound_certificate.py` 与检查器 `check_finite_state_certificate.py` 分开实现：检查器不导入生成器，独立重做 \(\mathbb Q(\sqrt3)\) 精确算术，重建根闭包、自动机、积图，并逐边验证势函数不等式。两者只用 Python 标准库。2026-09-04 复跑检查器通过，确认第七次删除不可达。
- 信任边界：正确性依赖这个 Python 检查器，尚未在证明助手中形式化。
- 它只解决 Example 5.3，不证明一般的 Conjecture 13.4，也不证明一般的 sandwich 命题。

## 在本问题中的作用

- 它回答了 Chen–Hu 留下的问题：Example 5.3 虽有大小 7 的相交集（\(N'(W)\ge7>N(W)=6\)，见 [[intersecting-invariant]]），却不是猜想的反例，最优界在这里成立。
- 它给出“可实现删除数严格小于 \(N'(W)\)”的第一个具体实例：这里任何删除路径至多停留 6 次，所以 Chen–Hu 的七面墙不能由任何 Hecke 删除序列实现，\(N'(W)L_m\) 严格大于真实预算。后续问题见 [[open-directions]]。
- 它确立了“有限状态证书”的方法，随后用于 sandwich 的全长度判定（[[sandwich-language-certificate]]）和秩 4 扫描。

## 常见误区

- 旧的截断盒（\(\ell(x)\le6\)）在这里不构成证据，见 [[exact-verifier]]；全长度结论只来自本证书。
- 174 状态自动机不能换成 100 状态的最小 cone DFA：DFA 语言等价不保留删除历史。
- \(A+B\le6\) 限制的是停留次数，不是直接限制 \(v\)-次数；权重 \(a,b\) 是在最后一步才代入的。

## 出处

- 研究仓库报告 `reports/example-5.3-finite-state-proof.md`（Q9）
- 研究仓库报告 `reports/computational-verification.md` §11
- 研究仓库 `certificates/example-5.3-finite-state.json`、`certificates/README.md`、`certificates/SHA256SUMS`
- 研究仓库 `sagecode/finite_state_bound_certificate.py`、`sagecode/check_finite_state_certificate.py`
- 主项目 `progress.md` 2026-09-04（证书复核）
- Chen–Hu v10 Example 5.3
