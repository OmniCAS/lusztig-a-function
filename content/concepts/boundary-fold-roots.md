## 陈述

在[[fold-paths|路径]]的状态 \(w\)、字母 \(s\) 处折叠时（\(sw<w\)），称

\[
\eta=-w^{-1}\alpha_s
\]

为这次折叠的**折叠根**。它属于 \(N(w)\)，并且 \(N(sw)=N(w)\setminus\{\eta\}\)。

取 \(D\) 为最大次数，\(f_{a,y,y}\) 的次数为 \(D\)，并且 \(y\) 在所有这样的元素中最短（[[closed-coefficient]]）；固定一条从 \(y\) 回到 \(y\)、折叠权为 \(D\) 的路径，记 \(C=C(y)\)。

**Tang 2026 Lemma 4.3.** 设 \(\gamma\in\partial C\)，\(\eta\) 是这条路径上某次折叠的折叠根，\(\eta\ne\gamma\)。则 \(r_\gamma\eta\) 是正根。

**Tang 2026 Lemma 4.4.** \(\partial C\) 的每个根都是这条路径上某次折叠的折叠根。

**Lemma 4.3 的证明思路。** 折叠发生的状态 \(w\) 满足 \(C(w)=C\)（[[maximal-path-cone|Lemma 4.2]]）。取 \(\gamma\) 的见证 \(c_\gamma\)（[[cone-boundary|Lemma 3.1]]），则 \(N(w)\cap\mathrm{Inv}(c_\gamma)=\{\gamma\}\)，所以 \(\gamma\) 在 \(N(sw)\) 和 \(\mathrm{Inv}(c_\gamma)\) 里，而 \(\eta\) 都不在。若 \(\delta=-r_\gamma\eta\) 是正根，则 \(\eta+\delta\) 是 \(\gamma\) 的正倍数；反演集的补集对正组合封闭，这迫使 \(\delta\) 同时属于 \(N(w)\) 和 \(\mathrm{Inv}(c_\gamma)\)，于是 \(\delta=\gamma\)，进而 \(\eta=\gamma\)，矛盾。

**Lemma 4.4 的证明。** 若某个 \(\gamma\in\partial C\) 不是折叠根，把路径的**每个状态都右乘 \(r_\gamma\)**。左乘与右乘可交换，所以穿越仍是穿越。在每次折叠处，字母 \(s\) 是新状态 \(wr_\gamma\) 的左下降当且仅当 \(r_\gamma w^{-1}\alpha_s<0\)，即 \(r_\gamma\eta>0\)，这正是 Lemma 4.3；所以折叠仍然合法，折叠权不变。这样得到一条从 \(yr_\gamma\) 回到 \(yr_\gamma\)、折叠权为 \(D\) 的路径，于是 \(\deg f_{a,yr_\gamma,yr_\gamma}=D\)。但 Lemma 3.1 给出 \(\ell(yr_\gamma)=\ell(y)-1\)，与 \(y\) 最短矛盾。∎

**交给下一步的结论。** 对每个 \(\eta\in\partial C\)，存在 \(w\) 使 \(C(w)=C\) 且 \(w\eta=-\alpha_t\) 是某个单根的相反数。

## 直观理解

锥的每面围墙都必须在路径上“被用过”：路径在某个状态处正对着这面墙折叠了一次。如果有一面墙从没被用过，就可以把整条路径关于这面墙做镜像，得到一条同样重、却从更短的元素出发的闭路径。\(y\) 已经最短，所以不可能。

## 例子

**\(\widetilde A_1\)，\(L=\ell\)**：\(D=1\)，\(y=a=s\)，路径是在状态 \(s\) 处用字母 \(s\) 折叠一次，折叠根 \(\eta=-s^{-1}\alpha_s=\alpha_s\)。\(C(s)\) 的边界是 \(\{\alpha_s\}\)，确实是折叠根。

**\(A_2\)，\(L=\ell\)**：\(D=3\)，最短的 \(y\) 是 \(w_0\)（次数不超过长度，\(\ell(y)\ge3\)）。三次折叠都在状态 \(w_0\)，字母依次是 \(s,t,s\)，折叠根是 \(-w_0\alpha_s=\alpha_t\)、\(-w_0\alpha_t=\alpha_s\)、\(\alpha_t\)。\(C(w_0)=\{e\}\) 的边界是 \(\{\alpha_s,\alpha_t\}\)，两个都是折叠根。

**假设不能丢。** \(A_2\) 的锥 \(C(st)=\{e,s\}\) 只有一个代表 \(st\)，它唯一的左下降 \(s\) 给出的折叠根是 \(-(st)^{-1}\alpha_s=\alpha_s+\alpha_t\)；边界根 \(\alpha_t\) 不是任何折叠根。这个锥不来自一条最大闭路径，Lemma 4.4 不适用于它。

## 在本问题中的作用

这是证明里第一次用到 \(y\) 最短。它的结论是[[boundary-simple-roots|短论证]]的全部输入：短论证只需要“每个边界根都形如 \(-w^{-1}\alpha_t\)，\(C(w)=C\)”。Tang 的原路线从这里接 Lemma 4.5 和 Proposition 4.6。Lean 条目：[sharp-fold-roots](#/lean/item/sharp-fold-roots)。

## 常见误区

- 这是关于**那条最大闭路径**与**最短的 \(y\)** 的结论，不是任意锥的性质。
- 折叠根取决于折叠时的状态 \(w\)，不是起点 \(y\)。

## 出处

- Tang 2026 Lemma 4.3、Lemma 4.4。
- Lean：`LusztigBound/Sharp/FoldRoots.lean`。
