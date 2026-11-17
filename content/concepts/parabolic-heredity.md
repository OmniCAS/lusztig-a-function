## 陈述

对 \(w\in W\)，记 \(\operatorname{supp}(w)\) 为 \(w\) 的约化字中出现的生成元集合。由 [[matsumoto-theorem]]，辫子关系不改变出现的字母，所以它与约化字的选取无关。

称 \((W,I,x,y)\) 为一个 **sandwich 反例**，如果 \(I\subseteq S\) 球形、\(\ell(w_I)=N(W)\)、\(x\in W^I\)、\(y\in{}^IW\)，并且 \(\ell(xw_Iy)<\ell(x)+\ell(w_I)+\ell(y)\)（见 [[sandwich-necessary]]）。

**引理（抛物遗传，LeanProver）。** 设 \((W,I,x,y)\) 是 sandwich 反例，令
\[
J=I\cup\operatorname{supp}(x)\cup\operatorname{supp}(y).
\]
则在 Coxeter 系统 \((W_J,J)\) 中，\((W_J,I,x,y)\) 仍是 sandwich 反例；特别地 \(N(W_J)=\ell(w_I)=N(W)\)，即 \(I\) 在 \(W_J\) 中仍达到最大长度。

### 证明

由 [[parabolic-subgroup]]，\((W_J,J)\) 是 Coxeter 系统，其长度函数就是 \(W\) 的长度函数的限制。\(x,y,w_I\) 都在 \(W_J\) 中，所以条件 \(\ell(xs)>\ell(x)\)（\(s\in I\)）和失败不等式在 \(W_J\) 中与在 \(W\) 中完全相同，即 \(x\in W_J^{\,I}\)、\(y\in{}^IW_J\)，且 sandwich 失败。最后，\(J\) 的球形子集也是 \(S\) 的球形子集，所以 \(N(W_J)\le N(W)=\ell(w_I)\)；又 \(I\subseteq J\)，所以 \(N(W_J)\ge\ell(w_I)\)。\(\square\)

**推论 1（极小反例满支撑）。** 若 sandwich 反例存在，取秩 \(|S|\) 最小的一个，则 \(I\cup\operatorname{supp}(x)\cup\operatorname{supp}(y)=S\)。

**推论 2（结合文献）。** 对任何 sandwich 反例，\(W_J\) 的 Coxeter 矩阵同时含有标号 2 和标号 3，并且 \(|J|\ge4\)。理由：按项目对文献的阅读，[[xi-2012-complete-graph]]（无标号 2，即完全图）、[[li-shi-2019-no-three]]（无标号 3）和 [[zhou-2013-rank-three]]（秩 3）都证明了 \(\deg f_{x,y,z}\le N(W)\)，再由 [[sandwich-necessary]]，这些类上 sandwich 成立。秩不超过 2 的情形也都落在这些类中，或者是有限群（有限时只有 \(I=J\)，\(x=y=e\)）。这一推论依赖已发表的证明，项目只引用、没有逐行复核。

**补充（本页给出，项目报告未单独写出）。** 极小反例的 Coxeter 图是连通的。若 \(W=W_1\times W_2\) 可约，则 \(N(W)=N(W_1)+N(W_2)\)、\(\ell(w_I)=\ell(w_{I_1})+\ell(w_{I_2})\)，所以每个分量上都达到最大；陪集条件和长度都按分量相加，失败必然发生在某个分量里，从而得到秩更小的反例。

## 直观理解

sandwich 失败只“看见”实际用到的生成元。图中其余的部分只可能制造更长的球形子集，那只会让 \(I\) 不再最大；而缩小到 \(W_J\) 不会破坏 \(I\) 的最大性。所以失败性质向下遗传，可以用经典的“极小反例”办法：极小反例必须用到全部生成元，图必须是连通的“混合图”（同时有交换的生成元对和标号 3 的边）。

## 例子

**秩 4 尾部。** 设目标 \(I=\{a,b\}\)、\(m_{ab}=M\)（\(I_2(M)\) 型），外点为 \(c,d\)。如果 \(x,y\) 只用到 \(a,b,c\)，反例就落在秩 3 的 \(W_{\{a,b,c\}}\) 中，已被 Zhou 覆盖。所以以 \(I_2(M)\) 为 core 的秩 4 反例，必须让两个外点 \(c,d\) 都出现在 \(\operatorname{supp}(x)\cup\operatorname{supp}(y)\) 中。

**Example 5.3 的形状。** core \(\{s_1,s_2\}\cong I_2(6)\)，外点 \(s_3,s_4\) 都用标号 3 连 \(s_2\)、用标号 2 连 \(s_1\)。矩阵同时含 2 和 3，秩为 4，所以遗传引理排除不了它；需要专门的证书（[[sandwich-language-certificate]]）。

## 在本问题中的作用

- 它说明为什么秩 4 只需扫描连通矩阵、只需关心混合图。[[literature-coverage]] 正是按“是否混合”统计的：尾部开放义务中 80.5% 的行、已扫秩 4 类中 95.3% 不是混合图。
- 它把各秩的结果串起来：一旦秩 4 被完全解决，任何秩 5 反例都必须满支撑。这可以用来给 cone 证书和秩 5 搜索剪枝。

## 常见误区

- 遗传只向下：\(W_J\) 里的反例（\(I\) 在 \(W_J\) 中最大）不一定是 \(W\) 里的反例，因为 \(I\) 在更大的 \(W\) 中可能不再达到 \(N(W)\)。
- \(J\) 由这个三元组的支撑决定，不是 \(W\) 的任意抛物子群。
- “混合图”的结论来自文献定理加上 LeanProver 的必要性定理，不是纯组合事实。

## 出处

- LeanProver 2026-10-15 文献重读讨论。该论证目前没有写入主项目 `progress.md` 或任何报告；`progress.md` 的 2026-10-15 条目只记录了 label 23 补记和文献覆盖统计。
- 主项目报告 `reports/large-label-tail-literature-coverage-all-outside-v2.md`（混合图统计）
- 主项目 `progress.md` 2026-10-15（Xi、Zhou、Shi–Yang、Li–Shi 证明的都是 \(\deg f\le N(W)\) 形式）
- Björner–Brenti 2005 §2.4（抛物子群的长度）
