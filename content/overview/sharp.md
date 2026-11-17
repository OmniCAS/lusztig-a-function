Qiyue Tang，*Lusztig's sharp bound for Hecke algebras*，预印本 hexagon:2611.00210（未经同行评审）。这篇预印本给出 Lusztig 最优界猜想（Lusztig 2003 Conjecture 13.4，Chen–Hu 论文里的 Conjecture 1.1）的证明。本站的 Lean 形式化沿用这个证明，把其中一段换成了更短的直接归纳，并通过 comparator 认证了结论。这一页讲清楚这个证明：它分几步，每一步在做什么，为什么需要它，以及那段更短的论证。

## 结论与现状

设 \((W,S,L)\) 是有限秩正权 Coxeter 群，\(T_xT_y=\sum_zf_{x,y,z}T_z\)（[[structure-constants-f]]）。则

\[
\max_{x,y,z\in W}\deg_vf_{x,y,z}\;=\;N_L(W)\;=\;\max\{L(w_I)\mid I\subseteq S,\ W_I\ \text{有限}\}.
\]

也就是说，\(N_L(W)\) 是界，而且是最小的界（[[sharp-bound-theorem|最优界定理]]）。这正是[问题导读](#/problem)里的猜想。由 Lusztig 2003 Lemma 13.5 及其反方向（本站在 Lean 中一并认证），同一个数也是 Kazhdan–Lusztig 基结构常数的最大次数，所以 [[a-function|\(a\)-函数]]满足 \(a(z)\le N_L(W)\)，并且对某个 \(z\) 取到等号（[Lean 条目](#/lean/item/a-function)）。

**本站怎样陈述这个结论。** 定理在 Lean 里证明，并通过 comparator 认证（[Lean 条目](#/lean/item/sharp-bound)）。证明沿用 Tang 的预印本，其中通向 Proposition 5.5 的一段论证换成了本站形式化时找到的直接归纳（下面“短论证”一节）。照着 Tang 做的部分没有发现错误。被换掉的那一段，现在所有陈述都已通过 comparator 认证：Proposition 4.6、5.1 与 Theorem 5.4 由短论证证明，Lemma 4.5、5.2 和 Lemma 5.3 的存在性部分单独证明。Lean 确认的是这些陈述；论文自己的证明里，只有 Lemma 4.5 和 Lemma 5.3 存在性部分的证明被形式化，对其余的证明我们不作判断。Lemma 5.3 中“最大公共后缀”的部分没有形式化。这个结论目前由形式化验证，而不是由已发表的文献确立。

**证明依赖什么。** 只依赖 Chen–Hu 的 Theorem 1.3：它保证存在某个界，从而存在最小的界 \(D\)（[[chen-hu-main-theorem]]）。证明之后只在标准基 \(T_w\) 里做，不用 Kazhdan–Lusztig 基，不用任何正性猜想，对所有正权函数一视同仁。所以两篇合起来才是完整的证明：Chen–Hu 说“有界”，Tang 说“最小的界就是 \(N_L(W)\)”。

## 为什么重要

\(N_L(W)\) 不能再小，这是早就知道的：\(T_{w_I}T_{w_I}\) 的 \(T_{w_I}\) 系数次数恰是 \(L(w_I)\)（[[nlw-lower-bound|\(N_L(W)\) 不能再小]]、[[longest-element-square|\(T_{w_I}^2\) 的展开]]）。Lusztig 猜测它恰好够用，Xi 在等参数情形单独提出过同样的问题。Chen–Hu 证明存在某个界 \(N'_L(W)\)，但这个界在 Chen–Hu 的 Example 5.3 里严格大于 \(N_L(W)\)（[[example-5-3]]）。所以 Chen–Hu 之后，问题从“有没有界”变成“最好的界是多少”。[[bound-hierarchy|三个层级]]里的最高一层现在也成立了。

这件事有两层意义。第一，它把 \(a\)-函数的最大值确定下来：\(\max_za(z)=N_L(W)\)，一个只由有限抛物子群决定的数。第二，[问题导读](#/problem)里列出的那些以 Lusztig 2003 Conjecture 13.4 为前提的结论（例如 Xi 对最低双边胞腔的描述，见 [[lowest-two-sided-cell]]）因此不再是条件性的；这些推论本身没有在本站形式化。Lusztig 的猜想 P1–P15 在一般不等参数情形仍然开放（[[lusztig-p1-p15]]）：最优界只是它们需要的前提之一。

## 证明一览

设 \(D\) 是真正的最大次数。先找一个**闭**的系数 \(f_{a,y,y}\)（第二、第三个下标相同）达到次数 \(D\)，并取 \(y\) 尽量短。把 \(T_aT_y\) 的展开看成从 \(y\) 出发的路径，次数 \(D\) 来自一条回到 \(y\) 的路径上总权为 \(D\) 的若干次“折叠”。\(y\) 的极小性迫使 \(y\) 有很特殊的形状：\(y=u\,w_J\)，其中 \(w_J\) 是某个有限抛物子群的最长元，\(u\) 是最短陪集代表，并且 \(u\,w_J\,u^{-1}\) 是约化的。有了这个形状，把 \(T_a\) 的作用“压缩”到陪集 \(uW_J\) 上，比较 \(K\) 次幂的次数，就得到 \(D\le L(w_J)\le N_L(W)\)。另一个方向 \(D\ge N_L(W)\) 早已知道。

## 证明路线

整个证明是五件事，下表把它们拆成十步，每一步都有一个概念页和一个 Lean 条目。

| 步 | 内容 | 概念页 | Tang 的位置 | Lean 条目 |
|---|---|---|---|---|
| A | 次数不相消 | [[degree-no-cancellation]] | Lemma 2.1 | [sharp-positivity](#/lean/item/sharp-positivity) |
| B | 迹、对称性与闭系数 | [[closed-coefficient]] | §2，Lemma 2.2 | [sharp-trace](#/lean/item/sharp-trace)、[sharp-reduction](#/lean/item/sharp-reduction) |
| C | 路径：穿越与折叠 | [[fold-paths]] | §2 | [sharp-paths](#/lean/item/sharp-paths) |
| D | 延拓锥与它的边界 | [[cone-boundary]] | §3，Lemma 3.1 | [sharp-cone](#/lean/item/sharp-cone) |
| E | 最大路径上锥不变 | [[maximal-path-cone]] | Lemmas 4.1–4.2 | [sharp-maximal](#/lean/item/sharp-maximal) |
| F | 边界根都是折叠根 | [[boundary-fold-roots]] | Lemmas 4.3–4.4 | [sharp-fold-roots](#/lean/item/sharp-fold-roots) |
| G | 边界根都是单根（**短论证**） | [[boundary-simple-roots]] | 代替 Lemma 4.5 到 Theorem 5.4；其中 Proposition 4.6、5.1 与 Theorem 5.4 的陈述由它认证 | [sharp-simple](#/lean/item/sharp-simple)、[4.6](#/lean/item/sharp-prop-4-6)、[5.1](#/lean/item/sharp-prop-5-1)、[5.4](#/lean/item/sharp-thm-5-4) |
| H | \(y=u\,w_J\) | [[tang-prop-5-5|Proposition 5.5]] | Proposition 5.5 | [sharp-prop-5-5](#/lean/item/sharp-prop-5-5) |
| I | 抛物压缩：\(D\le L(w_J)\) | [[parabolic-compression]] | §6 | [sharp-compression](#/lean/item/sharp-compression) |
| J | 下界：\(D\ge N_L(W)\) | [[nlw-lower-bound|\(N_L(W)\) 不能再小]] | Lemma 6.1 | [lower-bound](#/lean/item/lower-bound) |

五件事是：

1. **闭系数与最短的 \(y\)**（A、B）：最大次数可以由一个闭系数 \(f_{a,y,y}\) 达到；取最短的这样的 \(y\)。
2. **路径与锥**（C、D、E）：\(f_{a,y,y}\) 的次数来自一条闭路径；路径经过的每个状态都有同一个延拓锥。
3. **边界根都是折叠根**（F）：锥的每面边界墙都在路径上某次折叠处出现。这里第一次用到 \(y\) 最短。
4. **边界根都是单根**（G、H）：于是锥的边界只是若干单根，\(y=u\,w_J\)。
5. **压缩**（I、J）：在 \(W_J\) 的 Hecke 代数里比较幂的次数，得到 \(D\le L(w_J)\)。这里第二次用到 \(y\) 最短。

### 第一步：最大次数与闭系数

一切次数论证的基础是[[degree-no-cancellation|次数不相消]]（Lemma 2.1）：\(\xi_s=v^{L(s)}-v^{-L(s)}\) 的首项系数是 \(+1\)，结构常数是这些 \(\xi_s\) 的乘积之和，系数非负。所以把若干个结构常数相加，首项不会互相抵消：和的次数是各项次数的最大值，积的次数是次数之和。此后每一句“这一项的次数是多少，所以整体的次数至少是多少”都靠它。

令 \(\tau(X)\) 为 \(X\) 中 \(T_e\) 的系数，则 \(\tau(XY)=\tau(YX)\)，由此得到结构常数的对称性 \(f_{x,y,z}=f_{y,z^{-1},x^{-1}}=f_{x^{-1},z,y}\)。Lemma 2.2 说：若某个 \(f_{x,y,z}\) 的次数是 \(D\)，则有 \(a\) 使 \(f_{a,y,y}\) 的次数是 \(D\)。证明是比较 \(T_{x^{-1}}(T_xT_y)=(T_{x^{-1}}T_x)T_y\) 中 \(T_y\) 的系数：

\[
\sum_zf_{x,y,z}^{\,2}=\sum_af_{x^{-1},x,a}\,f_{a,y,y}.
\]

左边的次数是 \(2D\)（不相消），右边每项的次数至多 \(D+D\)，所以某一项的两个因子都达到 \(D\)。要闭的系数，是因为后面要把 \(T_a\) 反复作用（取幂），起点和终点相同才能首尾相接（[[closed-coefficient]]）。

### 第二步：路径与锥

写 \(a=s_m\cdots s_1\)（约化），从状态 \(y\) 出发依次左乘 \(s_1,\dots,s_m\)。在状态 \(w\) 遇到字母 \(s\) 时，可以**穿越**，状态变成 \(sw\)；当 \(sw<w\) 时也可以**折叠**，状态不变，乘上 \(\xi_s\)。\(T_aT_y\) 中 \(T_z\) 的系数是所有从 \(y\) 到 \(z\) 的路径的贡献之和，由不相消，它的次数就是路径的最大**折叠权**（各次折叠处 \(L(s)\) 之和）。这和 Chen–Hu 的[[deletion-expansion|删除展开]]是同一件事的镜像：Chen–Hu 沿 \(y\) 的约化字做右乘，那里的“删除”就是这里的“折叠”（[[fold-paths]]）。所以 \(\deg f_{a,y,y}=D\) 给出一条从 \(y\) 回到 \(y\)、折叠权为 \(D\) 的路径，后面的几何都在分析这条路径。

Tang 的**延拓锥** \(C(w)=\{c\mid\ell(wc)=\ell(w)+\ell(c)\}\) 就是本站 L2 层的 [[cone-types|cone type]] \(\mathcal T(w)\)：可以接在 \(w\) 右边而不缩短的元素。本站和 Tang、Lean 用同一个约定 \(N(w)=\{\beta>0\mid w\beta<0\}\)（[[inversion-set]]）。锥的**边界** \(\partial C\) 是围出这片 chamber 的墙：正根 \(\gamma=d\alpha_s\)，其中 \(d\in C\) 而相邻的 chamber \(ds\notin C\)。Lemma 3.1 给出三件事：每个边界根都有一个只把它隔开的“见证”，因此 \(\partial C\subseteq N(w)\) 对每个 \(C(w)=C\) 的 \(w\) 成立；\(\ell(wr_\gamma)=\ell(w)-1\)；并且 \(C\) 恰好是这些墙围出的区域，即 \(c\in C\) 当且仅当对所有 \(\gamma\in\partial C\) 有 \(c^{-1}\gamma>0\)（[[cone-boundary]]）。后面最常用的是最后一条：**要证 \(c\in C\)，只需检查 \(c^{-1}\) 不把任何一个边界根变成负根**，也就是没有一面边界墙隔开 chamber \(c\) 与 \(e\)。

Lemma 4.1 说：若 \(\deg f_{x,b,c}=D\)，则 \(C(b)=C(c)\)。想法是：设 \(bs>b\)，比较 \(T_xT_{bs}=(T_xT_b)T_s\) 中 \(T_c\) 的系数，

\[
f_{x,bs,c}=f_{x,b,cs}+[\,cs<c\,]\;\xi_s\,f_{x,b,c}.
\]

若 \(cs<c\)，右边第二项的次数是 \(D+L(s)>D\)，与 \(D\) 是界矛盾。所以 \(b\) 的右上升也是 \(c\) 的右上升；再用对称性得到反方向，沿约化字一步步走下去，两个锥相等。Lemma 4.2 把同样的论证用在“切开的两段”上：把 \(a\) 写成约化的 \(a=hk\)，若 \(\deg f_{k,b,d}+\deg f_{h,d,c}=D\)，则 \(C(b)=C(d)=C(c)\)。折叠权为 \(D\) 的路径在任一状态 \(d\) 处切开，正好满足这个条件，所以**这条路径的每个状态都和起点有同一个锥**（[[maximal-path-cone]]）。

### 第三步：边界根都是折叠根

在状态 \(w\)、字母 \(s\) 处折叠时（\(sw<w\)），称 \(\eta=-w^{-1}\alpha_s\) 为这次折叠的**折叠根**；它属于 \(N(w)\)，并且 \(N(sw)=N(w)\setminus\{\eta\}\)。Lemma 4.3 说：若 \(\gamma\in\partial C\)，\(\eta\) 是路径上某次折叠的折叠根而 \(\eta\ne\gamma\)，则 \(r_\gamma\eta\) 是正根。

Lemma 4.4 由此得到：**\(\partial C(y)\) 的每个根都是这条路径上某次折叠的折叠根**。若某个边界根 \(\gamma\) 不是折叠根，就把路径的每个状态都右乘 \(r_\gamma\)。穿越仍是穿越；在每次折叠处，由 Lemma 4.3，\(s\) 仍是新状态 \(wr_\gamma\) 的左下降，所以折叠仍然合法，权不变。这样得到一条从 \(yr_\gamma\) 回到 \(yr_\gamma\)、折叠权为 \(D\) 的路径，即 \(\deg f_{a,yr_\gamma,yr_\gamma}=D\)。但 Lemma 3.1 说 \(\ell(yr_\gamma)=\ell(y)-1\)，与 \(y\) 最短矛盾（[[boundary-fold-roots]]）。

这一步交给下一步的，只是一句话：对每个边界根 \(\eta\)，存在 \(w\) 使 \(C(w)=C\) 且 \(w\eta=-\alpha_t\) 是某个单根的相反数。

### 第四步：边界根都是单根

这是证明的中心，也是本站换掉的那一段。Tang 的论证要把边界整体当成一个有限反射子群的单根系来研究；本站的论证只看一面墙，在一个有限的“房间”里一步步把它推向单位元。详见下面“短论证”一节（[[boundary-simple-roots]]）。

结论是：\(\partial C(y)=\{\alpha_i\mid i\in J\}\)，\(J\) 是 \(y\) 的右下降集，\(W_J\) 有限。令 \(u=y\,w_J\)，它没有 \(J\) 中的右下降，于是 \(y=u\,w_J\)，\(\ell(y)=\ell(u)+\ell(w_J)\)。\(u\) 不翻转任何 \(\alpha_i\)（\(i\in J\)），所以由 Lemma 3.1，\(u^{-1}\in C(y)\)：

\[
\ell(u\,w_J\,u^{-1})=\ell(y\,u^{-1})=\ell(y)+\ell(u)=2\ell(u)+\ell(w_J).
\]

这就是 Proposition 5.5（[[tang-prop-5-5|Proposition 5.5]]）。

### 第五步：压缩到有限抛物子群

记 \(w=w_J\)。对 \(h\in W_J\) 令 \(p_h=f_{a,u,uh}\)，\(P=\sum_{h\in W_J}p_hT_h\)，这是 \(W_J\) 的 Hecke 代数里的一个元素。Proposition 6.3 说，\(T_a\) 在陪集 \(uW_J\) 上的作用，就是在 \(W_J\) 的 Hecke 代数里左乘 \(P\)（只看落回陪集的部分）：\(f_{a,uk,uh}=\sum_{h'}p_{h'}f_{h',k,h}\)。

- **次数估计**（Proposition 6.3，依据 Lemma 6.2 对 \(T_uT_hT_{u^{-1}}\) 系数的估计）：\(\deg p_h\le D-L(h)\)。来源是 \(T_yT_{y^{-1}}=T_uT_w^2T_{u^{-1}}\) 的展开和 \(\deg f_{w,w,h}=L(h)\)。
- **满支撑**（Lemma 6.4）：有某个 \(h\) 取到等号，并且这样的 \(h\) 的约化字用到 \(J\) 的每个字母。否则 \(h\in W_{I'}\)，\(I'\subsetneq J\)，那么 \(f_{a,u\,w_{I'},u\,w_{I'}}\) 的次数也是 \(D\)，而 \(u\,w_{I'}\) 比 \(y\) 短。这是第二次用到 \(y\) 最短。
- **取幂**（Lemma 6.5）：取 \(K=\ell(w)+1\)。对这样的 \(h\)，\(T_h^K\) 中 \(T_w\) 的系数首一，次数 \(K\,L(h)-L(w)\)（反复乘 \(h\) 时“升则走，降则留”，\(K\) 步之内必定到达最长元）。所以 \(P^K\) 中 \(T_w\) 的系数次数至少 \(K(D-L(h))+K\,L(h)-L(w)=KD-L(w)\)。
- **上界**（Proposition 6.6、Lemma 6.7）：\(P^K\) 中 \(T_w\) 的系数被 \(T_a^KT_u\) 中 \(T_{uw}\) 的系数控制。由迹的循环性和 \(u\,w\,u^{-1}\) 约化，后者等于 \(T_a^K\) 中 \(T_{uwu^{-1}}\) 的系数，次数至多 \((K-1)D\)：\(K\) 个因子相乘，只做了 \(K-1\) 次乘法。

合起来 \(KD-L(w)\le(K-1)D\)，即 \(D\le L(w_J)\le N_L(W)\)（[[parabolic-compression]]）。Proposition 5.5 在这里的作用很具体：若 \(u\,w\,u^{-1}\) 不是约化的，\(T_uT_{(uw)^{-1}}\) 就不是单个基元素，上界里会多出一个至多为 \(D\) 的次数，不等式就失去内容。

### 第六步：下界与收尾

反方向 \(D\ge N_L(W)\) 是经典的：\(f_{w_I,w_I,w_I}\) 首一、次数 \(L(w_I)\)（Lemma 6.1，[[nlw-lower-bound|\(N_L(W)\) 不能再小]]）。两个方向合起来就是定理。最小的例子是无限二面体群 \(\widetilde A_1\)、\(L=\ell\)：\(D=1\)，\(y=s\)，\(a=s\)，\(f_{s,s,s}=\xi_s\)；\(u=e\)，\(J=\{s\}\)，\(P=T_s\)，\(K=2\)，\(T_s^2\) 中 \(T_s\) 的系数是 \(\xi_s\)，次数 \(1=KD-L(w)\)，上界 \((K-1)D=1\)，两边相等。

### 依赖关系一览

A 是一切次数论证的基础；B、C 用 A；E 用 A、B、D；F 用 C、D、E 和 \(y\) 最短；G 用 D、F；H 用 D、G（G 的假设由 F 提供）；I 用 A、B、H 和 \(y\) 最短；定理是 H、I、J 加上 Chen–Hu 的 Theorem 1.3。\(y\) 的极小性一共用两次：Lemma 4.4 和 Lemma 6.4。有限秩在数学上用在两处：\(N_L(W)\) 是良定义的最大值；Chen–Hu 的 Theorem 1.3（最大次数存在）。Lean 里“\(I\) 的元素都是某个元素的右下降，所以 \(W_I\) 有限”这一步也借用了有限秩，但这条事实对任何 Coxeter 系统都成立。

## 短论证：边界根都是单根

### 陈述

**命题。** 设 \(C\) 是一个延拓锥，并且每个边界根 \(\eta\in\partial C\) 都形如 \(-w^{-1}\alpha_t\)，其中 \(C(w)=C\)（这正是第三步的结论）。则 \(\partial C\) 的每个元素都是单根。

### 直观

把 \(C\) 看成一片 chamber，单位元 \(e\) 在其中。边界根 \(\gamma=d\alpha_j\) 的意思是：\(C\) 里的 chamber \(d\) 贴着墙 \(\gamma\)。要证的是 \(e\) 自己就贴着这面墙，因为贴着 \(e\) 的墙恰好是单根。做法是让 \(d\) 朝 \(e\) 走：在 \(d\) 处取一面朝 \(e\) 的墙 \(t\)，它和 \(d\) 处已经贴着边界的那些墙 \(J\) 一起张成一个有限的“房间”，即 \(W_I\) 的一个陪集；在这个房间里把 \(d\) 换成 \(c=d\,(w_Iw_J)^{-1}\)。它仍然贴着墙 \(\gamma\)：\(\gamma=c\,\alpha_{j'}\)，其中 \(\alpha_{j'}=w_Iw_J\alpha_j\) 是单根。唯一要担心的是 \(c\) 会不会跑出 \(C\)。会让它跑出去的边界墙，从 \(d\) 看过去必须是这个房间里的一面墙；而“每个边界根都是折叠根”恰好说明，这样的墙只能是 \(d\) 处的面板本身，也就是 \(J\) 里的墙，它们不构成障碍。\(c\) 留在 \(C\) 里之后，数一下长度就知道 \(d=c\cdot w_Iw_J\) 是约化的：\(c\) 是 \(d\) 的前缀，正是这个房间里离 \(e\) 最近的 chamber，所以确实向 \(e\) 走近了一步。

### 证明

每个边界根都可以写成 \(\gamma=d\alpha_j\)，\(d\in C\)。对 \(\ell(d)\) 归纳，证明：只要 \(d\in C\) 且 \(d\alpha_j\in\partial C\)，\(d\alpha_j\) 就是单根。\(d=e\) 时显然。设 \(d\ne e\)，取 \(d\) 的一个右下降 \(t\)，令

\[
J=\{\,i\in S\mid d\alpha_i\in\partial C\,\},\qquad I=J\cup\{t\}.
\]

（\(J\) 是 chamber \(d\) 上属于 \(C\) 的边界的那些墙；\(t\notin J\)，因为 \(d\alpha_t<0\)。）

**第 1 步：\(W_I\) 有限。** 对任何 \(C(w)=C\) 的 \(w\)：\(d\in C(w)\)，所以 \(wd\) 是约化的，\(t\) 仍是 \(wd\) 的右下降；对 \(i\in J\)，\(d\alpha_i\in\partial C\subseteq N(w)\)，所以 \(wd\,\alpha_i<0\)。于是 \(I\) 的元素全是 \(wd\) 的右下降，\(W_I\) 有限，并且 \(wd=q\,w_I\)，\(q\) 是陪集 \(qW_I\) 的最短代表。

**第 2 步：令 \(u=w_Iw_J\)，则对每个 \(\eta\in\partial C\)，\(u\,d^{-1}\eta\) 是正根。** 记 \(\beta=d^{-1}\eta\)，它是正根，因为 \(d\in C\)。\(u\in W_I\) 只翻转 \(W_I\) 的正根，所以若 \(u\beta<0\)，则 \(\beta\) 是 \(W_I\) 的正根。由假设取 \(w\) 使 \(C(w)=C\)、\(w\eta=-\alpha_{t'}\)，按第 1 步写 \(wd=q\,w_I\)，则

\[
q\,(-w_I\beta)=-wd\,\beta=-w\eta=\alpha_{t'}.
\]

\(-w_I\beta\) 是 \(W_I\) 的正根，写成 \(\sum_{i\in I}c_i\alpha_i\)（\(c_i\ge0\)）。各 \(q\alpha_i\) 都是正根，它们的非负组合是单根 \(\alpha_{t'}\)，所以只有一个 \(c_i\) 非零，\(-w_I\beta=\alpha_i\) 是单根。\(w_I\) 把 \(I\) 的单根映到 \(I\) 的单根的相反数，所以 \(\beta=-w_I\alpha_i\) 也是 \(I\) 的单根 \(\alpha_{i'}\)。于是 \(d\alpha_{i'}=\eta\in\partial C\)，即 \(i'\in J\)。而对 \(i'\in J\)，\(u\alpha_{i'}=w_I(w_J\alpha_{i'})\) 是正根：\(w_J\alpha_{i'}\) 是 \(W_J\) 的负根，再被 \(w_I\) 翻回正的。这与 \(u\beta<0\) 矛盾。

**第 3 步：\(c=d\,u^{-1}\) 在 \(C\) 里，并且更短。** 由第 2 步，\(c^{-1}\eta=u\,d^{-1}\eta>0\) 对所有边界根成立，所以由 Lemma 3.1，\(c\in C\)。取 \(C\) 的一个代表 \(w\)，按第 1 步写 \(wd=q\,w_I\)，则 \(\ell(wc)=\ell(w)+\ell(c)\)。另一方面 \(wc=(wd\,w_I)(w_Iw_Jw_I)=q\cdot(w_Iw_Jw_I)\)，长度是 \(\ell(q)+\ell(w_J)\)；而 \(\ell(wd)=\ell(w)+\ell(d)=\ell(q)+\ell(w_I)\)。两式相减，

\[
\ell(c)=\ell(d)-\bigl(\ell(w_I)-\ell(w_J)\bigr)<\ell(d).
\]

**第 4 步：收尾。** \(\gamma=d\alpha_j=c\,(u\alpha_j)\)，而 \(u\alpha_j=w_I(w_J\alpha_j)\) 经过两次“最长元把单根映到单根的相反数”，是一个单根 \(\alpha_{j'}\)。所以 \(\gamma=c\,\alpha_{j'}\)，\(c\in C\) 更短，由归纳假设 \(\gamma\) 是单根。∎

整个论证用到的只有：Lemma 3.1（见证与半空间描述）、第三步的结论、有限抛物子群的标准事实（最长元翻转 \(W_I\) 的全部正根；\(\ell(w_Ik)=\ell(kw_I)=\ell(w_I)-\ell(k)\)；最短陪集代表的长度可加；最长元把单根映到单根的相反数；最短代表把 \(W_I\) 的正根映到单根时，那个根本身是单根）。这些标准事实在 Lean 里单独证明（[sharp-parabolic-length](#/lean/item/sharp-parabolic-length)）。

### 两个例子

**一步走回 \(e\)。** 取 \(A_2\)，\(S=\{s,t\}\)，锥 \(C=C(s)=\{e,t,ts\}\)，边界 \(\partial C=\{\alpha_s\}\)。它的代表 \(w=s\) 满足 \(w\alpha_s=-\alpha_s\)，假设成立。取 \(d=ts\in C\)、\(j=t\)：\(d\alpha_t=\alpha_s\in\partial C\)。这时 \(J=\{t\}\)，\(d\) 的右下降是 \(s\)，\(I=\{s,t\}\)，\(w_I=sts\)，\(u=w_Iw_J=ts\)，\(c=du^{-1}=e\)，\(u\alpha_t=\alpha_s\)。一步就从 \(d=ts\) 走回 \(e\)，读出 \(\gamma=\alpha_s\) 是单根。

```widget cone
group: A2
w: s
d: ts
j: t
steps: all
fallback: figures/a2-short-argument.svg
alt: 短论证在 A₂ 中的一步
caption: 图：阴影是锥 \(C(s)\)，它的边界只有墙 \(\alpha_s\)（蓝）。\(d=ts\) 贴着这面墙；房间 \(dW_I\)（紫色虚线）就是整个 \(W\)，其中离 \(e\) 最近的 chamber 是 \(c=e\)，它也贴着同一面墙。“重来”后可以逐步重放；“A₂：C(st)”是下面的反面例子，Ã₂ 里有一个从长度 10 的房间出发、五步沿墙走回 \(e\) 的例子。
```

**假设不能丢。** 仍取 \(A_2\)，锥 \(C=C(st)=\{e,s\}\)，边界 \(\partial C=\{\alpha_t,\ \alpha_s+\alpha_t\}\)：chamber \(e\) 贴着墙 \(\alpha_t\)（因为 \(t\notin C\)），chamber \(s\) 贴着墙 \(s\alpha_t=\alpha_s+\alpha_t\)（因为 \(st\notin C\)）。这个锥只有一个代表 \(w=st\)，它唯一的左下降是 \(s\)，对应的折叠根是 \(-(st)^{-1}\alpha_s=\alpha_s+\alpha_t\)；\(\alpha_t\) 不是折叠根，命题的假设不成立，边界里也确实有非单根。所以第三步（它用到 \(y\) 最短）不能省：一般的锥，边界根不必是单根。

![A₂ 的锥 C(s) 与 C(st) 及其边界](figures/a2-cone-boundaries.svg)

*图：\(A_2\) 的六个 chamber 与三面墙。左边是锥 \(C(s)=\{e,t,ts\}\)，边界只有单根的墙 \(\alpha_s\)（蓝）；右边是锥 \(C(st)=\{e,s\}\)，边界是墙 \(\alpha_t\)（单根，蓝）与墙 \(\alpha_s+\alpha_t\)（非单根，橙）。墙 \(\alpha_s+\alpha_t\) 只贴着 chamber \(s\)，不贴着 \(e\)。*

### 与论文路线的对照

Tang 的原路线先证明整个边界 \(\partial C\) 是一个有限反射子群的典范单根系（Lemma 4.5、Proposition 4.6，用到 Dyer 的反射子群理论和二面体反射子群的反演集）；再用“有限子群含于某个有限抛物子群的共轭”和一个正则泛函，把边界写成 \(d\,\Pi_J\)（Proposition 5.1）；然后用 Bruhat 序的子字性质（Lemma 5.2）和弱序中有界子集的并（Lemma 5.3），最后得到边界就是 \(\Pi_K\)（Theorem 5.4）。这些被引用的经典结果 Mathlib 里都没有。短论证不经过反射子群，只用一个有限抛物子群的陪集，直接证明每个边界根是单根；在 Lean 里约 460 行。

| | Tang 的路线 | 短论证 |
|---|---|---|
| 研究对象 | 整个边界，作为反射子群的单根系 | 一面墙，沿 chamber 走向 \(e\) |
| 主要工具 | Dyer 的反射子群理论、有限子群的共轭、Bruhat 子字性质、弱序的并 | Lemma 3.1 与有限抛物子群的标准事实 |
| 输入 | Lemma 4.4 | Lemma 4.4 |
| 输出 | 边界是 \(\Pi_K\) | 每个边界根都是单根 |

两条路线的输入和输出一样，所以证明的其余部分（Proposition 5.5 与 §6）不受影响。反过来，Tang 路线上的三条结论可以从短论证得到：Proposition 4.6 与 Proposition 5.1 的陈述是它的推论，Theorem 5.4 的陈述用同样的归纳证明（假设从“边界根都是折叠根”换成“边界形如 \(d\,\Pi_J\)”，锥是任意的）。这三条陈述都已通过 comparator 认证。Lemma 4.5、5.2、5.3 在短论证里用不到，后来也单独证明并认证了：Lemma 4.5 按论文的证明，Lemma 5.2 改用反演集，Lemma 5.3 只有存在性部分（“最大公共后缀”要用弱序中的并，没有形式化）。

## 与 Chen–Hu 证明的关系

两篇论文都在标准基里工作，研究的都是 \(T_xT_y\) 展开时“删掉”或“折叠”的那些字母，但问的问题不同。Chen–Hu 要证明删除的次数一致有界，把每次删除翻译成一面墙，证明这些墙两两相交，再用 Ramsey 定理和 Gram 矩阵控制相交墙族的大小（[论文导读](#/paper-guide)）。这样得到的界 \(N'(W)\cdot L_m\) 一般不是最优的。

Tang 不去估计墙的个数，而是利用“最大次数已经存在”这一点：取一个达到最大次数的闭系数和最短的 \(y\)，用极小性把 \(y\) 的形状逼出来，再把问题压缩到一个有限抛物子群里，在那里最大次数一目了然。所以 Chen–Hu 的 Theorem 1.3 在这里只用一次，用来保证最大次数 \(D\) 存在；Chen–Hu 的几何（相交集、Ramsey–Gram）不进入 Tang 的证明。

两边的镜像关系值得记住：Chen–Hu 沿 \(y\) 的约化字做**右乘**，记录“删除”；Tang 沿 \(a\) 的约化字做**左乘**，记录“折叠”。两者用同一个乘法规则，只是方向相反。

## 论文与形式化

comparator 认证的四条命题是：`conjecture_1_1`（Chen–Hu 的 Conjecture 1.1 作为命题成立）、`sharp_bound`（同一件事，展开写）、`sharp_bound_attained`（某个 \(f_{x,x,x}\) 以系数 1 含 \(v^{N_L(W)}\)）、`sharp_bound_isLeast`（\(N_L(W)\) 是最小的界）。它们只依赖两份可信定义文件里的 Hecke 代数、结构常数与 \(N_L(W)\) 的定义，所以“证明了什么”可以直接读这些陈述，不必读证明（[Lean 条目](#/lean/item/sharp-bound)）。

和论文相比的差别：

- **被换掉的一段**：Lemma 4.5 到 Theorem 5.4 换成上面的短论证。这一段的陈述现在都已认证（Lemma 5.3 只有存在性部分）；论文自己的证明里，只有 Lemma 4.5 和 Lemma 5.3 存在性部分的证明被形式化。
- **次数不相消**：Lean 用的性质是“零或首项系数为正”，比论文的“\(\xi_s\) 的非负系数多项式”弱，但足够用。
- **其余部分**（§2、Lemma 3.1、Lemmas 4.1–4.4、§6）照论文做，形式化时没有发现错误。

整个证明在 Lean 里大约四千行，分布在十几个文件中；每一步对应的 Lean 条目见上面的路线表，概念页上也有 Lean 面板。

## 记号与容易说错的地方

- \(N(w)=\{\beta>0\mid w\beta<0\}\)，\(\mathrm{Inv}(c)=N(c^{-1})\)。Tang、Lean 和本站的 [[inversion-set]] 页用同一个约定。
- Tang 的 \(C(w)\) 就是本站的 \(\mathcal T(w)\)（[[cone-types]]）。“边界根”是锥 \(C(y)\) 的边界，不是 \(y\) 的反演集：\(\partial C\subseteq N(w)\)，一般远小于 \(N(w)\)。
- 路径是沿 \(a\) 左乘，Chen–Hu 的删除序列是沿 \(y\) 右乘。
- 短论证的假设是第三步的结论，不是对任意锥都成立的事实（见上面的反面例子）。
- 证明不重新证明“有界”，它从 Chen–Hu 的结论出发。
- \(N_L(W)\)、\(N(W)=N_\ell(W)\)、\(N'(W)\)、\(N'_L(W)\) 是四个不同的量：前两个是最优界（一般权与等参数），后两个是 Chen–Hu 的界。

## 还没做的

Tang 的预印本未经同行评审；本站的验证是形式化验证，不替代审稿。Tang 对 Proposition 4.6、5.1、Lemma 5.2 与 Theorem 5.4 的证明没有形式化（这些陈述都已用别的证法证明并认证）；Lemma 5.3 中“最大公共后缀”的部分没有形式化。Chen–Hu 的 §5.2–5.3 没有形式化。Lusztig 的猜想 P1–P15 在一般不等参数情形仍然开放。最优界还能推广到任意秩、局部的形式和多个参数（只有证明思路，没有形式化）；这些推广、由它变成无条件的结论以及相关的猜想，见[问题的延伸](#/extensions-guide)。
