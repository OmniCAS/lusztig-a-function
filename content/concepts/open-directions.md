## 内容

**最优界证明之后（2026-11）。** [[sharp-bound-theorem|最优界]]现在由本站的 Lean 形式化证明，问题的重心随之移动。[问题的延伸](#/extensions-guide)一页整理了四类后续内容，每一条都标明状态：

- **能证明的推广**（只有证明思路，没有形式化）：局部最优界 \(\deg f_{x,y,z}\le N_L(W_{\mathrm{supp}(x)\cap\mathrm{supp}(y)})\)，任意秩，多参数的 Newton 多面体形式；
- **变成无条件的结论**：每个有限秩、正权的 \((W,S,L)\) 都有[[lowest-two-sided-cell|最低双边胞腔]]（由最优界加上 Xi、Xie 的推导，推导本身没有形式化）；Lusztig 2020 的问题 (c) 现在对所有有限秩都有意义；
- **相关的已有猜想**：P1–P15，Xi 关于最低双边胞腔的猜想，Lusztig 关于双边胞腔只有有限个的猜想，Bonnafé 的半连续性猜想，锥型与自动机的猜想；
- **本项目的猜想与问题**：达到最大次数的 \(f_{x,y,z}\) 中的 \(z\) 是否都形如 \(x\cdot w_I\cdot y\)（有数值证据）；首项系数可以是 2；局部的 \(a\)-函数界；\(\tilde P\) 只保留等 \(a\) 值的版本也有反例（已在 Lean 里认证（内核计算，[形式化条目](#/lean/item/conj-p-tilde-eq-b3)）；反例恰有 8 个这一点只是计算，已由两个独立程序复现）。

**更早的方向：改进 Chen–Hu 的方法（写于最优界证明之前）。** 下面汇总 LeanProver 当时提出、**尚未验证**的方向。它们是研究建议，不是定理，也不是正式的猜想。背景是：[[chen-hu-main-theorem]] 给出的界是 \(N'_L(W)=N'(W)\cdot\max_sL(s)\)，而 [[lusztig-conjecture-13-4]] 要的是 \(N_L(W)\)（后者现已证明，用的是另一种方法，见 [[sharp-bound-theorem|最优界定理]]；下面的方向关于改进 Chen–Hu 方法本身）。两者之间有两次信息损失：

1. 把“真正能由 Hecke 删除实现的墙”放宽成“全部两两相交的墙”（[[chen-hu-thm-1-4]] 只有“删除序列 \(\Rightarrow\) 相交集”这一个方向）；
2. 把每次删除的真实权重 \(L(s_{i_n})\) 放宽成 \(\max_sL(s)\)。

**方向 1：只研究可实现的相交集。** 定义 \(N_{\mathrm{real}}(W)\) 为可实现删除序列长度的上确界，可能有 \(N_{\mathrm{real}}(W)<N'(W)\)。Example 5.3 已有答案：由 [[example-5-3-certificate]]，任何删除路径至多停留 6 次，所以那里 \(N_{\mathrm{real}}(W)=6<7\le N'(W)\)，Chen–Hu 的七面墙不能由删除序列实现。一般情形下如何刻画“可实现”，仍是开放的。

**方向 2：加权相交不变量。** 直接控制 \(\sum_nL(s_{i_n})\)，给每面墙赋权 \(\mathrm{wt}(H_n)=L(s_{i_n})\)，寻找带权的团（clique）上界并与 \(N_L(W)\) 比较，而不是先控制删除个数再乘 \(\max_sL(s)\)。

**方向 3：替换 Ramsey 粗界。** [[ramsey-gram]] 只用了“内积颜色有限”。可尝试 Gram 矩阵谱方法、有限距离集与 spherical code 界、Coxeter 图的禁子图、反射子群与有限抛物闭包、Helly 型或 oriented matroid 方法。目标不仅是显式的界，还要解释极值相交集的结构。

**方向 4：分类 \(N'(W)>N(W)\) 的最小现象。** 秩 4 是否是严格不等式首次可能出现的秩？Example 5.3 的 \(N'(W)\) 究竟是 7 还是更大？哪些 Coxeter 图允许在最大球形根集之外再加一面仍两两相交的墙？这种额外的墙是否总不可实现？

**方向 5：sandwich 研究线的后续。** 一般的最大球形 sandwich 命题（见 [[sandwich-necessary]]）在 2026-10 时仍未解决；现在它由 Conjecture 13.4 的证明推出（[[sandwich-open-question]]）。下面的下一步写于此前，它们不再决定命题的真假，只关系到能否给出独立的组合证明：

- 完成对 \(M\) 一致的秩 4 尾部证明（[[tail-obligations]]），优先处理 1,940 个混合行；
- 把 Example 5.3 的根表、状态表和势函数不等式形式化到证明助手，并尝试把 174 状态的势函数压缩成一条手写引理；
- 反例搜索改为改变 Coxeter 图的 interface（core 外 elementary root 的深度与分叉），例如两个外点都形成多边 interface 的秩 5 系统，而不是扩大 \((x,y)\) 的词长盒子。

**方向 6：2026-10-15 讨论中的新想法（均未验证）。**

- 用 v10 附录 B 的 dominance 反链给混合情形做必要条件筛选，见 [[dominance-antichain-filter]]。
- 检查附录 B 构造的 \(\mathcal Q_z\) 能否总选成“整体有限”（其中的反射生成有限群），而不只是两两有限。若能，\(\mathcal Q_z\) 落在某个有限反射子群里，有望得到 \(|\mathcal Q_z|\le N(W)\)。Example 5.3 说明只有“两两有限”是不够的。
- 对 \(I_2(M)\) core 重走 Li–Shi Lemma 2.10 / Theorem 3.5 的论证，只为“删除对标号为 3”补分析，并借用 Zhou 的局部引理（见 [[literature-coverage]]）。

## 直观理解

方向 1–4 针对的是 Chen–Hu 方法本身：哪一步放宽丢掉了最优性，能否收回来。方向 5–6 针对的是 LeanProver 的必要条件路线：先在越来越大的群族上证明或否定 sandwich 命题，再寻找跨多个球形块累积次数的机制。

## 例子

Example 5.3 是所有方向的公共试金石：\(N(W)=6\)，\(N'(W)\ge7\)，而真实可实现的删除数是 6。方向 1 问的就是：这种“几何上相交、代数上不可实现”的现象是否普遍，能否用某种局部结构刻画。

## 在本问题中的作用

这些方向标出了从“存在某个界”（Chen–Hu）走到“最优界 \(N_L(W)\)”（Lusztig）可能的路径，参见 [[bound-hierarchy]]。方向 1–6 都没有产生新的一般定理；最优界是用另一种方法（Tang 的路径与锥）证明的。

## 常见误区

- 这些都不是已证结果。只有方向 1 中关于 Example 5.3 的那一句，由项目证书严格推出。
- 方向 6 的第二条，即使“整体有限”总能做到，也还要用“有限反射子群包含于某个有限抛物子群的共轭”一类的标准事实才能推出 \(|\mathcal Q_z|\le N(W)\)；这一步尚未写出。

## 出处

- 研究仓库报告 `reports/conjectures-and-next-questions.md` §6–§8（方向 1–4 与“当前结论分层”）
- 研究仓库报告 `reports/lusztig-strong-conjecture.md` §8（两次信息损失）
- 研究仓库报告 `reports/computational-verification.md` §12、`reports/maximal-spherical-sandwich.md` 末节、`reports/example-5.3-finite-state-proof.md`“还没有解决什么？”一节（方向 5）
- LeanProver 2026-10-15 讨论（方向 6，尚未写入报告）
