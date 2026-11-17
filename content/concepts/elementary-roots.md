## 陈述

**定义**：正根 \(\beta\in\Phi^+\) 称为 **elementary root**（文献中也叫 small、humble 或 minimal root），如果它不支配除自身以外的任何正根（[[dominance-order]]）。记全体 elementary roots 为 \(E\)，并对 \(w\in W\) 记

\[
E(w)=N(w)\cap E .
\]

**定理**（Brink–Howlett 1993，Parkinson–Yau 引作 [4, Theorem 2.8]）：若 \((W,S)\) 有限秩，则 \(E\) 是有限集。因此 \(E(w)\) 只有有限多种取值。

**转移引理**（Parkinson–Yau Lemma 1.5，源自 Brink–Howlett；此处已换算到 Chen–Hu 的 \(N(w)\) 约定）：若 \(\ell(ws)>\ell(w)\)，则

\[
E(ws)=\big(\{\alpha_s\}\sqcup sE(w)\big)\cap E .
\]

Brink–Howlett 由此构造识别约化字的有限自动机，证明了有限生成 Coxeter 群都是自动群（automatic group）。

## 直观理解

elementary root 是 dominance 意义下的极小元：它的墙不被任何别的墙“挡在后面”。由于反演集向下封闭（\(\alpha\in N(w)\)、\(\alpha\operatorname{dom}\beta\) 推出 \(\beta\in N(w)\)），\(N(w)\) 中的每个根都支配 \(N(w)\) 中某个 elementary root，所以 \(N(w)\) 的“边界信息”集中在 \(E(w)\) 上。

转移引理是说：知道 \(E(w)\) 与下一个字母 \(s\)，就能算出 \(E(ws)\)，无需记住整个 \(N(w)\)。由于 \(\alpha_s\in E\)，“\(ws\) 是否降长”只需看 \(\alpha_s\in E(w)\) 与否（[[descent-root-criterion]]）。有限性则让这一切成为有限状态的计算。

## 例子

- **有限型**（如 A₂）：不同正根互不支配，\(E=\Phi^+\)。A₂ 中 \(E=\{\alpha_s,\alpha_t,\alpha_s+\alpha_t\}\)。
- **Ã₁**：\(\alpha_s+k\delta\)（\(k\ge1\)）支配 \(\alpha_s\)，\(\alpha_t+k\delta\) 支配 \(\alpha_t\)，所以 \(E=\{\alpha_s,\alpha_t\}\)。
- **Ã₂**：\(|E|=6\)（Parkinson–Yau Figure 13），恰为支撑在球形子集上的正根 \(\alpha_1,\alpha_2,\alpha_3,\alpha_1+\alpha_2,\alpha_2+\alpha_3,\alpha_1+\alpha_3\)。
- 一般地，支撑在某个球形子集上的正根都是 elementary 的，但包含可以是严格的；Parkinson–Yau 引述了二者相等的分类条件。
- **Example 5.3**（Chen–Hu 的秩 4 例子）：LeanProver 计算得到 23 个 elementary roots（见项目报告 `lusztig-strong-conjecture.md` §10）。

## 在本问题中的作用

elementary roots 是 LeanProver 全部“有限状态证书”的根基：\(E(w)\) 作为状态构成 Brink–Howlett 自动机，决定 [[cone-types]]（因而 sandwich 命题可化为有限判定），也承载 Example 5.3 的 Hecke 删除证书（[[cone-type-automaton]]、[[example-5-3-certificate]]）。在附录 B 一侧，它们是 dominance 序的极小元，与 [[two-spherical-set|2-spherical 集]]的反链刻画相呼应。

## 常见误区

- elementary 不等于单根，也不等于“深度最小”；Ã₂ 中 \(\alpha_1+\alpha_2\) 是 elementary 但不是单根。
- \(E(w)\) 决定 \(w\) 的 cone type，但不同的 \(E(w)\) 可能给出同一个 cone type（Example 5.3 中 174 个 \(E\)-状态只对应 100 个 cone type）。

## 出处

- Brink–Howlett, *A finiteness property and an automatic structure for Coxeter groups*, Math. Ann. 296 (1993)（定义、有限性定理、自动机构造）。
- Parkinson–Yau, Adv. Math. 398 (2022), arXiv:2107.09962, §1.3、Lemma 1.5、Figure 13。
- 文献笔记 `library/parkinson-yau-2022-cone-types.md`；项目报告 `lusztig-strong-conjecture.md` §10（Example 5.3 的 23 个 elementary roots、174 个状态）。
