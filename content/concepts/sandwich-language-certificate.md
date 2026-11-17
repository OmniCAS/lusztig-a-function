## 内容

固定 Coxeter 系统 \(W\) 和一个满足 \(\ell(w_I)=N(W)\) 的球形 \(I\)。要判定 [[sandwich-necessary|sandwich 命题]]：对全部 \(x\in W^I\)、\(y\in{}^IW\) 是否都有 \(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\)。这里有无穷多对 \((x,y)\)。

**语言改写。** 记 \(\mathrm{Red}(W)\) 为 \(W\) 的全部约化字。几个字拼起来仍约化，当且仅当它们代表的元素长度可加。所以 sandwich 命题等价于语言包含
\[
\mathrm{Red}(W^I)\cdot\mathrm{Red}(w_I)\cdot\mathrm{Red}({}^IW)\subseteq\mathrm{Red}(W),
\]
其中 \(\mathrm{Red}(W^I)\) 是 \(W^I\) 中元素的约化字，\(\mathrm{Red}({}^IW)\) 类似。由 Brink–Howlett 定理，\(\mathrm{Red}(W)\) 是正则语言，被有限状态的 [[cone-type-automaton]] 识别；左右两个陪集代表集的约化字语言也是正则的。正则语言的包含可以在有限多个状态上判定（见 [[finite-automaton]]）。

**实现**（研究仓库 `sagecode/sandwich_automaton_certificate.py`）。对 Example 5.3：

1. 构造 Brink–Howlett 自动机：23 个 elementary roots，174 个状态，408 条转移。“读入的字母不是升长”就进入一个“非约化”吸收态。
2. 用反向自动机的子集构造识别 \({}^IW\)。
3. 在积状态“（整串 \(xw_Iy\) 在 Brink–Howlett 自动机中的状态，\({}^IW\) 反向自动机的子集状态）”上做可达性搜索，检查是否有合法的 \(x,w_I,y\) 能走进非约化吸收态。

结果是：\(I=\{1,2\}\cong I_2(6)\) 探索了 126 个积状态，\(I=\{2,3,4\}\cong A_3\) 探索了 127 个，非约化吸收态都不可达。判定为 `proved_for_all_lengths`。

同一脚本还把 174 个状态最小化为 100 个 cone type，用来交叉检查 [[sandwich-cone-type]] 的 gate 唯一性：读完 \(w_I\) 后，\(I_2(6)\) 只有 1 个状态；\(A_3\) 有 3 个状态但合并为 1 个 cone type。右下降集为 \(I\) 的最短 cone 代表都唯一，正是对应的 \(w_I\)。

## 直观理解

“拼起来是否约化”是正则性质。所以“所有 sandwich 字都约化”这个无穷命题，相当于检查一个有限自动机有没有一条路径走到坏状态，与检查任意长字符串无关。

对比暴力搜索：研究仓库的 `sandwich_additivity_search.py` 在 \(\ell(x),\ell(y)\le8\) 的盒子里枚举了 \(130^2+71^2=21{,}941\) 个两侧分别可加的 sandwich，未见失败，耗时约 6 分钟；按报告的粗略外推，长度 12 时约 91 万对、约 4 小时。而且盒子再大也推不出全长度结论。

## 证据与范围

- 对 Example 5.3 的两个最大 core 都覆盖所有词长。
- 这个结论还有一条独立的来源：[[example-5-3-certificate]] 证明了 \(N(W)=6\) 是 bound，再由 [[sandwich-necessary]] 推出 sandwich。两条证据互相独立。
- 秩 4 大规模扫描（[[rank4-frontier]]）没有逐个做语言包含，而是直接检查 gate 唯一性。依据的是同一个等价定理，计算更省。
- 本方法只判定 sandwich 命题，不给出 Hecke 次数界；它也只对单个固定的 Coxeter 矩阵有效。
- 信任边界：结论依赖 Python 脚本的正确性，记录在机器可读证书里，未形式化。

## 在本问题中的作用

这是 sandwich 命题的第一个全长度证明，也是项目判定程序的原型。它说明对每个固定 Coxeter 群，sandwich 都是可判定的；此后的工作就从“检查单个群”转向“扫描整族群”和“对参数一致地证明”。

## 常见误区

- 有限盒通过不等于全长度成立；只有自动机可达性判定才覆盖所有词长。
- 这里用 100 状态的最小 cone DFA 是合法的，因为问题只涉及约化字语言；Hecke 删除证明却必须用 174 状态的自动机。

## 出处

- 研究仓库报告 `reports/example-5.3-finite-state-proof.md`，“Sandwich 候选命题在该例上怎样？”一节
- 研究仓库报告 `reports/maximal-spherical-sandwich.md`，“当前可靠状态”一节
- 研究仓库报告 `reports/computational-verification.md` §10–§11（有限盒搜索与耗时外推）
- 研究仓库 `certificates/example-5.3-sandwich-automaton.json`、`certificates/README.md`
- 研究仓库 `sagecode/sandwich_automaton_certificate.py`、`sagecode/sandwich_additivity_search.py`、`reports/sandwich-search-results.json`
