## 内容

设字母表 \(\Sigma\) 有限（本站中 \(\Sigma=S\)）。确定有限自动机（DFA）\(\mathcal M=(Q,\Sigma,\delta,q_0,F)\) 由有限状态集 \(Q\)、转移函数 \(\delta:Q\times\Sigma\to Q\)、初始状态 \(q_0\) 与接受状态集 \(F\subseteq Q\) 组成。它逐个读入字母，读完时若处于 \(F\) 中就接受该字。被接受的字的集合记为 \(L(\mathcal M)\)。能被某个 DFA 识别的语言叫正则语言（regular language）。

LeanProver 用到三种标准操作：

- **乘积自动机**：状态集 \(Q_1\times Q_2\)，\(\delta((p,q),a)=(\delta_1(p,a),\delta_2(q,a))\)，可同时跟踪两台机器。
- **语言包含**：\(L(\mathcal M_1)\subseteq L(\mathcal M_2)\) 可判定——只需在乘积图中检查 \(F_1\times(Q_2\setminus F_2)\) 不可达（\(\mathcal M_2\) 为完全 DFA）。
- **最小化**：每个正则语言有唯一的最小 DFA，其状态对应 Myhill–Nerode 等价类（\(u\sim u'\) 当且仅当对所有 \(v\)，\(uv\in L\Leftrightarrow u'v\in L\)）。

## 直观理解

DFA 用有限的记忆读任意长的字。于是“对所有长度的字成立”这类无限命题，变成有限图上的可达性问题——这正是 LeanProver 用它把无限量词化为有限检验的原因。

## 例子

无限二面体群 \(\langle s,t\mid s^2,t^2\rangle\) 的约化字恰是没有相邻相同字母的字。DFA：状态 \(q_0\)（起点）、\(q_s\)（上一个字母是 \(s\)）、\(q_t\)、死状态 \(\bot\)；\(\delta(q_s,s)=\bot\)、\(\delta(q_s,t)=q_t\)，对 \(q_t\) 对称，\(\bot\) 吸收一切；接受 \(\{q_0,q_s,q_t\}\)。读完一个非空约化字后，“将来还能接哪些字”只取决于最后一个字母——这正是 [[cone-types]] 在这个群里的样子。

## 在本问题中的作用

- [[cone-type-automaton]]：Brink–Howlett 证明任意有限秩 Coxeter 群的约化字构成正则语言，状态由 elementary roots 给出；最小 DFA 的状态对应 cone type。
- [[example-5-3-certificate]]：Example 5.3 的 Brink–Howlett 自动机有 174 个 elementary-inversion 状态，Hecke 展开积自动机有 \(174^2=30{,}276\) 个状态，max-plus 势函数逐边证明 \(A+B\le6\)、\(A\le3\)（项目报告 `example-5.3-finite-state-proof.md`）。
- [[sandwich-language-certificate]]：两个最大 core 的语言包含检查分别涉及 126 与 127 个积状态，最小 DFA 有 100 个状态（项目报告 `maximal-spherical-sandwich.md`）。
- 局限：每台自动机只对应一个固定的 Coxeter 矩阵；含参数 \(M\) 的无限族需要对 \(M\) 一致的语义桥（[[tail-obligations]]）。

## 出处

- 标准计算理论教材（如 Sipser, *Introduction to the Theory of Computation* 第 1 章）。
- Brink–Howlett 1993。
- 项目报告 `example-5.3-finite-state-proof.md`、`maximal-spherical-sandwich.md`。
