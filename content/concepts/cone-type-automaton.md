## 内容

设 \((W,S)\) 有限秩，\(\mathcal{L}(W,S)\) 为全部约化字（字母表 \(S\) 上的字）构成的语言。记号见 [[cone-types]]（\(\mathcal{T}(w)\)、\(\mathbb{T}\)）与 [[elementary-roots]]（\(E\)、\(E(w)=N(w)\cap E\)）。

**Cone-type 自动机**（Parkinson–Yau Theorem 1.23、Definition 1.24）：状态集为 \(\mathbb{T}\)，初态 \(\mathcal{T}(e)=W\)，转移

\[
\mu(\mathcal{T},s)=\begin{cases}\mathcal{T}(gs), & s\in\mathcal{T},\ \text{其中}\ g\ \text{任取使}\ \mathcal{T}(g)=\mathcal{T},\\ \dagger\ (\text{拒绝}), & s\notin\mathcal{T}.\end{cases}
\]

它良定义、恰好识别 \(\mathcal{L}(W,S)\)，并且由 Myhill–Nerode 定理，它是识别 \(\mathcal{L}(W,S)\) 的唯一最小 DFA（[[finite-automaton]]）。

**Brink–Howlett 自动机**（Parkinson–Yau Theorem 1.25 中的 \(\mathcal{A}_0\)，此处换算为 \(N\) 约定，读字顺序为从左到右）：状态是 \(E(w)\)，初态 \(\varnothing\)，

\[
A\xrightarrow{\ s\ }\begin{cases}(\{\alpha_s\}\cup sA)\cap E, & \alpha_s\notin A,\\ \dagger, & \alpha_s\in A.\end{cases}
\]

读完约化字 \(w\) 后停在 \(E(w)\)。映射 \(E(w)\mapsto\mathcal{T}(w)\) 把它满射到最小自动机上；一般并非单射。Parkinson–Yau 引述：\(\mathcal{A}_0\) 最小当且仅当 \(E\) 等于支撑在球形子集上的正根集。

## 直观理解

“一个约化字还能怎样往后接”只取决于它的 cone type；cone type 只有有限多种，于是可以用有限状态机逐字母地追踪。Brink–Howlett 自动机记住的是“附近的墙” \(E(w)\)，信息比必要的多；最小 DFA 只记住“未来可接的约化语言”，信息恰好够用。

## 例子

**Ã₁**：\(E=\{\alpha_s,\alpha_t\}\)。Brink–Howlett 状态为 \(\varnothing,\{\alpha_s\},\{\alpha_t\}\)：

\[
\varnothing\xrightarrow{s}\{\alpha_s\}\xrightarrow{t}\{\alpha_t\}\xrightarrow{s}\{\alpha_s\}\xrightarrow{t}\cdots,
\]

其中 \(\{\alpha_s\}\xrightarrow{t}(\{\alpha_t\}\cup\{\alpha_t+\delta\})\cap E=\{\alpha_t\}\)，而 \(\{\alpha_s\}\xrightarrow{s}\dagger\)。识别的正是交替字；3 个状态恰对应 3 个 cone type，已是最小 DFA。

**A₂**：\(E=\Phi^+\)，状态就是 6 个反演集。例如

\[
\varnothing\xrightarrow{s}\{\alpha_s\}\xrightarrow{t}\{\alpha_t,\alpha_s+\alpha_t\}\xrightarrow{s}\Phi^+ ,
\]

到达 \(\Phi^+\)（即 \(w_0\)）后任何字母都被拒绝。

**Example 5.3**：Brink–Howlett 自动机有 174 个状态，最小化后为 100 个 cone 状态（文献笔记 `parkinson-yau-2022-cone-types.md`）。

## 在本问题中的作用

这是 LeanProver“全长度证书”的底层机器：

- sandwich 命题化为乘积自动机上的语言包含，已对 Example 5.3 的两个最大 core 全长度验证（[[sandwich-language-certificate]]）；
- 秩 4 有限标号扫描逐个用 cone-gate 判定（[[rank4-frontier]]）；
- Example 5.3 的 Hecke 次数证书需要保留删除历史，因而使用 174 状态的 Brink–Howlett 自动机而不是 100 状态的最小 DFA（[[example-5-3-certificate]]）。

## 常见误区

- 最小 DFA 足以判断约化性与 cone type，但它会丢失 Hecke 删除路径所需的信息；“自动机识别约化字”不等于“自动机控制了结构常数次数”。
- 自动机只在固定的 \((W,S)\) 上有限；对一族标号 \(M\to\infty\) 的群，状态数一般随 \(M\) 增长（例如有限群 \(I_2(M)\) 的 cone type 个数等于 \(|W|=2M\)）。对 \(M\) 一致的论证是尾部义务的难点，见 [[tail-obligations]]。

## 出处

- Brink–Howlett, Math. Ann. 296 (1993), §3（自动机构造）。
- Parkinson–Yau, Adv. Math. 398 (2022), arXiv:2107.09962, Theorem 1.23、Definition 1.24、Theorem 1.25、Corollary 1.26、Theorem 1.28 证明中关于 \(\mathcal{A}_0\) 最小性的引述（其文献 [17] Theorem 1）。
- 文献笔记 `library/parkinson-yau-2022-cone-types.md`；项目报告 `maximal-spherical-sandwich.md`（126/127 积状态、100 个 cone types）。
