本页先给出 Lusztig 最优界猜想的完整陈述，再按符号在陈述中出现的顺序逐个解释。每一条只写定义、直观含义和必要的小例子，详细内容在链接的概念页中。猜想问的是：在无限 Coxeter 群中，Hecke 代数标准基乘积的系数次数是否有统一的上界，以及这个上界能否由群中有限的部分精确给出。

## 猜想的完整陈述

**Lusztig 的最优界猜想**（Lusztig 2003 Conjecture 13.4；有限秩的表述见 Chen–Hu v10 Conjecture 1.1）。设 \((W,S)\) 是有限秩 Coxeter 系统，\(L\) 是 \(W\) 上的正权函数，\(\mathcal H\) 是 \(\mathcal A=\mathbb Z[v,v^{-1}]\) 上相应的 Hecke 代数，其标准基 \(\{T_w\}_{w\in W}\) 的乘法写成 \(T_xT_y=\sum_{z\in W}f_{x,y,z}T_z\)。则

\[
\boxed{\ \deg_v f_{x,y,z}\ \le\ N_L(W):=\max\bigl\{L(w_I)\ :\ I\subseteq S,\ W_I\ \text{有限}\bigr\}\qquad\text{对所有 }x,y,z\in W\ }
\]

其中 \(W_I\) 是 \(I\) 生成的标准抛物子群，\(w_I\) 是它的最长元。不等式的等价写法是 \(v^{-N_L(W)}f_{x,y,z}\in\mathbb Z[v^{-1}]\)；用 Lusztig 的话说，\(N_L(W)\) 是 \((W,S,L)\) 的一个 bound（Lusztig 2003 §13.2）。见 [[lusztig-conjecture-13-4]]。

**\(a\)-函数形式。** 用 Kazhdan–Lusztig 基 \(\{c_w\}\) 代替 \(\{T_w\}\)，写 \(c_xc_y=\sum_zh_{x,y,z}c_z\)，令 \(a(z)=\max_{x,y}\deg_vh_{x,y,z}\)。猜想的另一种形式是

\[
a(z)\le N_L(W)\qquad\text{对所有 }z\in W .
\]

等参数 \(L=\ell\) 时，这就是 Xi 提出的问题（Xi 1994 Question 1.13(iv)，经 Chen–Hu v10 §1.1 转引）。

**两种形式的关系。** 对任意整数 \(c\ge0\)，“\(\deg_vf_{x,y,z}\le c\) 对所有 \(x,y,z\) 成立”与“\(\deg_vh_{x,y,z}\le c\) 对所有 \(x,y,z\) 成立”等价。前者推出后者是 Lusztig 2003 Lemma 13.5；反方向用同一组三角基变换即可，Xi 2012 §1.4(a) 与 Zhou 2013 §1.2 在等参数下把它作为已知事实陈述。所以两种形式是同一个猜想，连常数都相同（[[a-function-vs-degree]]）。按[[bound-hierarchy|有界性的层级]]来说：

- **层级 A**（\(a\) 有某个上界）与**层级 B**（\(f_{x,y,z}\) 有某个统一的次数界）等价，且常数相同。Chen–Hu 证明了它们（[[chen-hu-main-theorem]]）。
- **层级 C**（界可以取 \(N_L(W)\)）就是上面的猜想。它比 A、B 更强；Tang 的预印本给出证明，本站的 Lean 形式化验证了它（见下文“研究现状”）。

有两点要注意。第一，这个等价只在全局成立，不能逐个 \(z\) 比较：\(A_2\) 中 \(\max_{x,y}\deg_vf_{x,y,st}=2\)，而 \(a(st)=1\)。第二，Lusztig 2003 只在有界的前提下定义 \(a\)（Lusztig 2003 §13.6）；不预设有界时，可以把 \(a(z)\) 理解为 \(\sup_{x,y}\deg_vh_{x,y,z}\in\mathbb N\cup\{\infty\}\)，这正是 Lusztig 1985 §2.1 的原始定义。Chen–Hu 证明有界之后，两种理解不再有区别。

## 逐项解释陈述中的符号

下面按陈述中出现的顺序解释各个记号：先是群与权，再是 Hecke 代数与结构常数和“对所有 \(x,y,z\)”这个量词，然后是右边的有限抛物子群与 \(N_L(W)\)，最后是 \(a\)-函数形式用到的 KL 基。

### Coxeter 系统 \((W,S)\) 与“有限秩”

**定义。** Coxeter 系统由生成元集 \(S\) 与 Coxeter 矩阵 \((m_{st})\) 给出：\(W=\langle S\mid (st)^{m_{st}}=e\rangle\)，其中 \(m_{ss}=1\)，\(s\ne t\) 时 \(m_{st}\in\{2,3,\dots\}\cup\{\infty\}\)，\(m_{st}=\infty\) 表示不加关系（[[coxeter-system]]、[[coxeter-matrix]]）。**有限秩**只要求 \(|S|<\infty\)，群本身可以是无限的。习惯上用 Coxeter 图记录 \((m_{st})\)：每个生成元一个顶点，\(m_{st}\ge3\) 时连边并标上 \(m_{st}\)，标号 3 省略不写，\(m_{st}=2\)（交换）时不连边。元素 \(w\) 的**长度** \(\ell(w)\) 是把 \(w\) 写成生成元乘积所需的最少个数，达到它的写法叫约化表达式（[[length-reduced-word]]）。

**直观。** Coxeter 群是由反射生成、只规定两两夹角的群。有限群的情形早已解决，猜想的全部难度在无限群中。

**例子。** \(A_2\)：\(S=\{s,t\}\)，\(m_{st}=3\)，\(W\cong S_3\)，六个元素是 \(e,s,t,st,ts,sts=tst\)。\(\widetilde A_1\)：\(m_{st}=\infty\)，即无限二面体群，元素是交错字 \(e,s,t,st,ts,sts,\dots\)。两者都是秩 2 的[[dihedral-coxeter-i2m|二面体型]]。

### 正权函数 \(L\)

**定义。** 函数 \(L:W\to\mathbb Z\) 称为权函数，如果长度相加时它也相加：\(\ell(ww')=\ell(w)+\ell(w')\Rightarrow L(ww')=L(w)+L(w')\)；若还有 \(L(s)>0\) 对所有 \(s\in S\) 成立，就称为正权函数（[[weight-function]]）。\(L\) 由它在 \(S\) 上的值决定：\(L(w)\) 是 \(w\) 任一约化字中各字母的权之和。唯一的约束是：\(m_{st}\) 为奇数时 \(L(s)=L(t)\)（Lusztig 2003 §3.1）。\(L=\ell\) 称为等参数情形。

**直观。** \(L\) 给每个生成元一个“重量”。后面会看到，一次删除字母 \(s\) 恰好贡献 \(L(s)\) 的次数。

**例子。** \(A_2\) 中 \(m_{st}=3\) 是奇数，必须 \(L(s)=L(t)\)；\(B_2=I_2(4)\) 与 \(\widetilde A_1\) 中 \(L(s)\)、\(L(t)\) 可以独立地取任意正整数。

### Hecke 代数 \(\mathcal H\) 与标准基 \(T_w\)

**定义。** \(\mathcal H\) 是 Laurent 多项式环 \(\mathcal A=\mathbb Z[v,v^{-1}]\) 上以 \(\{T_w\}_{w\in W}\) 为基的自由模，乘法由下面两条决定（[[hecke-algebra]]、[[laurent-polynomial]]）：

\[
T_wT_{w'}=T_{ww'}\quad\text{当 }\ell(ww')=\ell(w)+\ell(w'),\qquad T_s^2=\xi_sT_s+1,\quad \xi_s:=v^{L(s)}-v^{-L(s)} .
\]

实际计算只需要[[hecke-multiplication-rule|乘法规则]]：

\[
T_wT_s=\begin{cases}T_{ws}, & ws>w,\\ T_{ws}+\xi_s\,T_w, & ws<w.\end{cases}
\]

是否出现第二项，取决于 \(s\) 是否属于 \(w\) 的右[[descent-set|下降集]] \(D_R(w)=\{s\in S:\ell(ws)<\ell(w)\}\)。对约化表达式 \(w=s_1\cdots s_q\) 有 \(T_w=T_{s_1}\cdots T_{s_q}\)；同一元素的不同约化表达式只差辫子关系（[[matsumoto-theorem]]），所以 \(T_w\) 与写法无关。

**直观。** 令 \(v=1\)，则 \(\xi_s=0\)，\(\mathcal H\) 退化为群代数 \(\mathbb Z[W]\)。形变只在“降长”时多出一项 \(\xi_sT_w\)，这是结构常数出现正次数的唯一来源。

**例子。** \(A_2\) 等参数（\(\xi=v-v^{-1}\)）：\(T_{st}T_s=T_{sts}\)，因为 \(st\cdot s\) 升长；而 \(T_{st}T_t=T_s+\xi\,T_{st}\)，因为 \(t\) 是 \(st\) 的右下降。

### 结构常数 \(f_{x,y,z}\) 与次数 \(\deg_v\)

**定义。** \(T_xT_y=\sum_zf_{x,y,z}T_z\) 中的系数 \(f_{x,y,z}\in\mathcal A\) 称为标准基结构常数；固定 \(x,y\) 时只有有限多个非零（[[structure-constants-f]]）。\(\deg_v\) 指 Laurent 多项式中 \(v\) 的最高次数，约定 \(\deg_v0=-\infty\)。“\(\deg_vf\le N\)”就是 \(v^{-N}f\in\mathbb Z[v^{-1}]\)。

**怎样计算。** 标准方法是[[deletion-expansion|删除展开]]：取约化字 \(y=s_1\cdots s_k\)，从 \(T_x\) 出发逐个右乘 \(T_{s_j}\)；每遇到降长，可以“删除”这个字母，即停在原地并乘上 \(\xi_{s_j}\)。于是 \(f_{x,y,z}\) 是若干 \(\xi_s\) 乘积之和，各项首项系数都是 \(+1\)，不会相消，所以 \(\deg_vf_{x,y,z}\) 等于所有到达 \(z\) 的路径中被删字母权和的最大值。

**直观。** 猜想问的是：一条乘法路径最多能“删掉”多少权重。

**例子。** \(A_2\) 等参数中，\(T_{sts}T_{sts}\) 里 \(T_{sts}\) 的系数是 \(\xi^3+\xi\)，次数为 3：\(\xi^3\) 来自三个字母全删，\(\xi\) 来自只删中间的一个。

### 量词“对所有 \(x,y,z\)”

**含义。** 对固定的 \(x,y\)，总有 \(\deg_vf_{x,y,z}\le\min\{L(x),L(y),L(z)\}\)（Li–Shi 2019 Lemma 2.1；[[naive-degree-bound]]），所以单个乘积有界是平凡的。猜想的实质在量词：**同一个**常数要管住全部三元组，而在无限群中 \(L(x)\)、\(L(y)\) 可以任意大。存在这样一个常数的性质叫[[boundedness-property|有界性]]；猜想进一步指定，这个常数可以取 \(N_L(W)\)。

**例子。** \(\widetilde A_1\) 中元素可以任意长，但任何乘积至多删除一次（见下面的算例），所以 \(\max\{L(s),L(t)\}\) 是统一的界。

### 标准抛物子群 \(W_I\) 与“\(W_I\) 有限”

**定义。** 对 \(I\subseteq S\)，\(W_I\) 是 \(I\) 生成的子群。它本身是以 \(I\) 为生成集的 Coxeter 群，长度与在 \(W\) 中计算的一致（[[parabolic-subgroup]]）。\(W_I\) 有限时称 \(I\) 为**球形子集**（[[spherical-subset]]）。判别方法：\(W_I\) 有限，当且仅当 Coxeter 图限制在 \(I\) 上的每个连通分支都属于有限型 \(A_n,B_n,D_n,E_6,E_7,E_8,F_4,H_3,H_4,I_2(m)\) 之一（[[finite-coxeter-classification]]）。空集与单点集总是球形的。

**直观。** 球形子集是无限群里“有限的局部块”。因为 \(S\) 有限，至多只有 \(2^{|S|}\) 个子集要检查。

**例子。** \(\widetilde A_1\) 的球形子集只有 \(\varnothing,\{s\},\{t\}\)；\(W_{\{s,t\}}=W\) 是无限的。

### 最长元 \(w_I\) 与 \(L(w_I)\)

**定义。** \(I\) 球形时，\(W_I\) 中有唯一的长度最大元 \(w_I\)。\(I\) 非空时它是对合；作为 \(W\) 的元素，它的左、右下降集都恰为 \(I\)；\(\ell(w_I)\) 等于 \(W_I\) 中反射的个数，也等于 \(W_I\) 的正根个数（[[spherical-subset]]）。\(L(w_I)\) 是 \(w_I\) 任一约化字中各字母的权之和。

**直观。** \(w_I\) 把 \(W_I\) 的基本 chamber 翻到正对面，恰好穿过 \(W_I\) 的每面墙一次。“\(I\) 中每个字母都是 \(w_I\) 的右下降”这一点，决定了它在下面下界论证中的作用。

**例子。** \(A_2\) 中 \(w_{\{s,t\}}=sts\)，\(\ell=3\)。\(I_2(m)\) 中 \(\ell(w_I)=m\)；\(m\) 为偶数时 \(L(w_I)=\tfrac m2\bigl(L(s)+L(t)\bigr)\)，\(m\) 为奇数时 \(L(w_I)=m\,L(s)\)。\(A_3\) 中 \(\ell(w_I)=6\)。

### 候选界 \(N_L(W)\)

**定义。** \(N_L(W)\) 是全部球形子集 \(I\) 上 \(L(w_I)\) 的最大值；等参数时记 \(N(W)=\max\ell(w_I)\)（[[nlw-candidate|候选最优界 \(N_L(W)\)]]）。\(L(w_I)\) 既不是 \(|I|\cdot\max_sL(s)\)，也不是 \(\ell(w_I)\cdot\max_sL(s)\)；加权时，最大值可以在与等参数时不同的 \(I\) 处取到。

**例子。**

- \(A_2\)：\(N(W)=3\)。\(\widetilde A_1\)：\(N_L(W)=\max\{L(s),L(t)\}\)，而不是 \(L(s)+L(t)\)，因为 \(\{s,t\}\) 不是球形的。
- 仿射 \(\widetilde A_2\)（三个生成元两两 \(m=3\)）：任意两个生成元生成 \(A_2\)，三个一起生成无限群，所以 \(N(W)=3\)。
- Chen–Hu Example 5.3（\(s_1\)–\(s_2\) 标号 6，\(s_2\)–\(s_3\)、\(s_2\)–\(s_4\) 标号 3，其余交换）：\(\{s_1,s_2\}\cong I_2(6)\) 与 \(\{s_2,s_3,s_4\}\cong A_3\) 都给出 6，而 \(\{s_1,s_2,s_3\}\) 是仿射型 \(\widetilde G_2\)，无限，所以 \(N(W)=6\)。取 \(L(s_1)=a\)、\(L(s_2)=L(s_3)=L(s_4)=b\)，则 \(N_L(W)=\max\{3a+3b,\,6b\}\)（[[example-5-3]]）。

### KL 基、\(h_{x,y,z}\) 与 \(a\)-函数

**定义。** [[bar-involution|Bar 对合]]是 \(\mathcal H\) 的环自同构，把 \(v\mapsto v^{-1}\)、\(T_w\mapsto T_{w^{-1}}^{-1}\)。[[kl-basis|Kazhdan–Lusztig 基]]元 \(c_w\) 是唯一满足

\[
\overline{c_w}=c_w,\qquad c_w-T_w\in\bigoplus_{y\in W}v^{-1}\mathbb Z[v^{-1}]\,T_y
\]

的元素（Lusztig 2003 Theorem 5.2），其中实际出现的只有 Bruhat 序下 \(y<w\) 的项。[[kl-structure-constants|KL 结构常数]]由 \(c_xc_y=\sum_zh_{x,y,z}c_z\) 定义，\(a(z)=\max_{x,y}\deg_vh_{x,y,z}\)（[[a-function]]；Lusztig 2003 §13.6）。

**直观。** \(a(z)\) 衡量 \(c_z\) 在所有乘积 \(c_xc_y\) 中能以多高的次数出现。它是胞腔理论的基本工具：Lusztig 的猜想 P4 说 \(a\) 在双边胞腔上为常数，并沿胞腔序向下增大（[[cells]]）。Lusztig 的 15 条胞腔猜想与渐近 Hecke 代数 \(J\) 都建立在 \(a\) 之上，而且都以有界性为前提（[[lusztig-p1-p15]]、[[asymptotic-ring-j]]）；这是有界性问题的主要来由。

**例子。** 秩 1，\(L(s)=k\)：\(c_s=T_s+v^{-k}\)，\(c_s^2=(v^k+v^{-k})\,c_s\)，所以 \(a(e)=0\)、\(a(s)=k\)。\(A_2\) 等参数：\(a(e)=0\)，\(a(sts)=3\)，其余四个元素的 \(a\) 值都是 1。

## 两个具体例子：A₂ 与 Ã₁

下面两例的完整计算见[[running-example-dihedral|贯穿算例]]。

**\(A_2\)，等参数。** \(N(W)=3\)。用删除展开计算 \(T_{sts}T_{sts}\)：取 \(y=s\cdot t\cdot s\)，删除位置的 8 个子集中有 7 个满足降长条件；\(\{2,3\}\) 不满足，因为删去位置 2 后当前元素是 \(st\)，而 \(st\cdot s\) 升长。合并得

\[
T_{sts}T_{sts}=T_e+\xi\,(T_s+T_t)+\xi^2\,(T_{st}+T_{ts})+(\xi^3+\xi)\,T_{sts}.
\]

遍历全部 36 对 \((x,y)\)，结构常数的最高次数恰为 3，在 \(T_{sts}T_{sts}\) 中取到；KL 基一侧 \(\max_za(z)=a(sts)=3\)。所以在 \(A_2\) 中猜想成立，而且取等号。对有限群这总是对的：平凡界 \(\deg_vf_{x,y,z}\le L(y)\le L(w_0)\) 已经够用（Lusztig 2003 Lemma 13.3）。

**\(\widetilde A_1\)，任意正权。** \(N_L(W)=\max\{L(s),L(t)\}\)。每个元素只有一个约化字，即交错字；非单位元的右下降集只含它的末字母。设在某一步删除了字母 \(s_i\)，此时当前元素以 \(s_i\) 结尾。\(y\) 的约化字是交错的，下一个字母 \(s_{i+1}\ne s_i\) 乘上去必然升长，而且此后每一步都升长，不能再删除。所以每个乘积至多删除一次，\(\deg_vf_{x,y,z}\le\max\{L(s),L(t)\}=N_L(W)\)，等号由 \(T_sT_s\) 或 \(T_tT_t\) 取到。例如

\[
T_{sts}T_{sts}=T_e+\xi_s\,T_s+\xi_t\,T_{sts}+\xi_s\,T_{ststs},
\]

与 Lusztig 2003 §13.4 的显式公式一致。

两个例子展示了猜想的两面。\(A_2\) 中删除可以连续进行，在 \(w_0\) 处一次删满 \(\ell(w_0)\) 个字母，这给出下界；\(\widetilde A_1\) 中群是无限的，但降长条件阻止删除累积，次数停在 \(N_L(W)\)。猜想断言：在任何有限秩 Coxeter 群中，一条乘法路径累积的删除权重，都不超过某个有限块一次删满所得的 \(L(w_I)\)。

## 候选界不能再小

先说明 \(N_L(W)\) 不能再小。取球形子集 \(I\) 与 \(w_I\) 的约化字 \(s_1\cdots s_m\)。因为 \(w_I^{-1}=w_I\)，

\[
T_{w_I}T_{w_I}=T_{w_I}T_{s_1}T_{s_2}\cdots T_{s_m}.
\]

每个 \(s_j\in I\) 都是 \(w_I\) 的右下降，所以每一步都可以停在 \(w_I\)。全部停留的路径给出 \(\xi_{s_1}\cdots\xi_{s_m}T_{w_I}\)，次数为 \(\sum_jL(s_j)=L(w_I)\)；其他到达 \(T_{w_I}\) 的路径删除次数更少，次数更低，而且所有贡献的首项系数都是 \(+1\)，不会相消。所以 \(\deg_vf_{w_I,w_I,w_I}=L(w_I)\)，任何 bound 都不小于 \(L(w_I)\)，取遍球形 \(I\) 即不小于 \(N_L(W)\)（Li–Shi 2019 Lemma 2.1；[[nlw-lower-bound|\(N_L(W)\) 不能再小]]、[[longest-element-square|\(T_{w_I}^2\) 的展开]]）。Chen–Hu 在 §5 开头用 \(a\)-函数的语言陈述了同一事实：任何 \(a\)-函数上界都不小于 \(N(W)\)（Chen–Hu v10 §5）。

因此猜想等价于说：**最小的 bound 恰好是 \(N_L(W)\)**。换句话说，猜想断言有限抛物子群内部“免费”产生的高次项就是全部来源：无论 \(x,y\) 多长，删除都不能在几个有限块之间累积出更高的次数。这是一种“局部控制全局”的断言：量词跑遍整个无限群，界却只读取有限多个有限抛物子群。

**难点在哪里。** 第一，降长条件是动态的：某个位置能否删除，取决于此前删掉了哪些字母，而不是原来的前缀（[[deletion-expansion]]）。第二，\(x,y\) 可以远离任何固定的有限块，平凡界 \(\min\{L(x),L(y)\}\) 随长度无限增长，不能直接使用。第三，删除可能先在一个有限块附近累积几次，再在另一个有限块附近累积几次；要证明总权重仍不超过单个有限块的 \(L(w_I)\)，就必须理解不同有限块之间如何相互作用。Chen–Hu 的几何方法给出了统一的上界，但在 Example 5.3 这样的例子中，几何上界（至少 7）严格大于 \(N(W)=6\)。

## 研究现状

### 已经证明的情形

按 Chen–Hu v10 §1.1 的综述，猜想（指具体的界 \(N_L(W)\)）在下列情形已经证明：

- \(W\) 有限，任意正权（Lusztig 2003 Lemma 13.3；[[finite-type-known]]）；
- 仿射 Weyl 群：\(L=\ell\) 见 Lusztig 1985 Theorem 7.2，加权情形见 Lusztig 2003 §13.4 的说明（[[lusztig-1985-affine]]）；
- right-angled Coxeter 群（\(m_{st}\in\{2,\infty\}\)），\(L=\ell\)：Belolipetsky 2004；
- Coxeter 图完全，\(L=\ell\)：Xi 2012（[[xi-2012-complete-graph]]）；任意正权：Shi–Yang 2016（[[shi-yang-2016-weighted-complete]]）；
- 秩 3，\(L=\ell\)：Zhou 2013（[[zhou-2013-rank-three]]）；任意正权：Gao 2022；
- 加权 universal Coxeter 群：Shi–Yang 2015；
- 不含标号 3，任意正权：Li–Shi 2019（[[li-shi-2019-no-three]]）。

仿射情形的证明借助 alcove 几何（Lusztig 1985 §7）；Xi、Zhou、Shi–Yang、Li–Shi 的证明则针对各自的图类分析约化表达式，依赖只涉及三四个生成元的局部禁止前缀引理（[[forbidden-prefix-lemmas]]）。这些方法都只覆盖特定的图类，一般情形至今没有证明。

### Chen–Hu：存在性已经解决

Chen–Hu 证明每个有限秩正权 Coxeter 群都有 bound \(N'_L(W)=N'(W)\cdot\max_sL(s)\)，其中 \(N'(W)\) 是 Tits 锥内部两两相交的根超平面族的最大大小（Chen–Hu v10 Theorem 1.3；[[chen-hu-main-theorem]]、[[intersecting-invariant|\(N'(W)\) 与 \(N'_L(W)\)]]）。记最小 bound 为 \(b(W)=\max_{x,y,z}\deg_vf_{x,y,z}\)，现在知道

\[
N_L(W)\ \le\ b(W)\ \le\ N'_L(W),
\]

猜想就是左边取等号。右边一般不能取等号：Example 5.3 中等参数时 \(N'(W)\ge7>6=N(W)\)（[[example-5-3]]）；即使在有限型 \(B_2\) 中，取 \(L(s)=1\)、\(L(t)=2\)，也有 \(N'_L(W)=8>6=N_L(W)\)。所以 Chen–Hu 的定理既没有证明、也没有否定最优界猜想。特别地，Example 5.3 **不是**反例：要否定猜想，必须找到具体的 \(x,y,z\) 使 \(\deg_vf_{x,y,z}>N_L(W)\)。论文本身的证明思路见[论文导读](#/paper-guide)页。

### 最优界：Tang 的证明与 Lean 验证（2026-11）

最优界猜想后来被证明了。Qiyue Tang 的预印本 *Lusztig's sharp bound for Hecke algebras*（hexagon:2611.00210，未经同行评审）给出证明；本站的 Lean 形式化沿用这个证明（其中通向 Tang 2026 Proposition 5.5 的一段论证换成了直接的归纳），完整地验证了它，并通过 comparator 认证：\(N_L(W)\) 是界，而且是最小的界（见[形式化条目](#/lean/item/sharp-bound)）。它用到 Chen–Hu 的 Theorem 1.3。结论由形式化验证，而不是由已发表的文献确立；下面关于 sandwich 的讨论写于证明出现之前；按 [[sandwich-necessary]]，猜想成立意味着 sandwich 命题对一切有限秩 Coxeter 群成立。证明怎样展开见[最优界的证明](#/sharp-guide)导读。

### 一个必要条件：最大球形 sandwich

取等参数 \(L=\ell\)，设 \(I\) 球形且 \(\ell(w_I)=N(W)\)。令

\[
W^I=\{x\in W:\ \ell(xw_I)=\ell(x)+\ell(w_I)\},\qquad {}^IW=\{y\in W:\ \ell(w_Iy)=\ell(w_I)+\ell(y)\}.
\]

\(W^I\) 恰好是最短左陪集代表的集合 \(\{x:\ell(xs)>\ell(x)\ \forall s\in I\}\)，\({}^IW\) 是最短右陪集代表的集合（[[coset-representatives]]）。LeanProver 证明了（[[sandwich-necessary]]）：若 \(N(W)\) 是 bound，则对所有 \(x\in W^I\)、\(y\in{}^IW\)，

\[
\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y).
\]

理由是 \(T_{xw_I}T_{w_Iy}=T_x\,T_{w_I}^2\,T_y\) 中含有 \(\xi^{N(W)}\,T_{xw_I}T_y\)。如果 \(xw_I\cdot y\) 长度不可加，\(T_{xw_I}T_y\) 中至少还能再删除一次，就得到次数 \(\ge N(W)+1\) 的项，而所有贡献都不会相消。这个条件有两个不能省略的限定：\(I\) 必须真正达到 \(N(W)\)，只要求 \(I\) 按包含关系极大是不够的（仿射 \(\widetilde C_2\) 中有反例）；它只是必要条件，不能推出猜想，因为删除可能在几个较小的有限块之间累积。

这个长度可加性本身（**最大球形 sandwich 命题**）对一般有限秩 Coxeter 群是否成立，目前未知，也没有找到反例（[[sandwich-open-question]]）。一个反例会给出显式的三元组 \((xw_I,\ w_Iy,\ z)\)，直接否定 Lusztig 2003 Conjecture 13.4。这种夹心形状并非偶然：受 Shi 关于仿射 Weyl 群的结果启发，Xi 猜测最低双边胞腔恰好由长度可加的乘积 \(x\cdot w\cdot y\) 组成，其中 \(w\) 是长度达到最大值的有限抛物子群最长元（Xi 2012 §1.8；[[lowest-two-sided-cell]]）。

### LeanProver 的证据

以下都是 LeanProver 的结果，不是文献结论。

- **Example 5.3 满足猜想。** 有限状态证书证明：对 \(L(s_1)=a\)、\(L(s_2)=L(s_3)=L(s_4)=b\) 的所有正权，都有 \(\deg_vf_{x,y,z}\le\max\{3a+3b,6b\}=N_L(W)\)（[[example-5-3-certificate]]，计算机辅助证明）。
- **秩 4 扫描。** 全部有限标号不超过 23（允许 \(\infty\)）的连通秩 4 Coxeter 矩阵，模去顶点重编号共 6,270,858 类，每一类都在全部词长上判定了 sandwich 命题，没有反例（[[rank4-frontier]]，计算证据）。因此秩 4 中若有反例，其 Coxeter 矩阵必有一个有限标号 \(\ge24\)。
- **极小反例的形状。** 由抛物子群上的遗传性并结合 Xi、Li–Shi、Zhou 的结果，秩最小的反例必须连通、满支撑、秩 \(\ge4\)，并且 Coxeter 矩阵同时含有标号 2 与标号 3（[[parabolic-heredity]]）。剩下的工作集中在秩 4 的大标号尾部（[[large-label-tail]]、[[literature-coverage]]）。

## 术语表

| 术语 | 含义 | 概念页 |
|---|---|---|
| Coxeter 系统 \((W,S)\) | 由对合 \(S\) 生成、只规定两两乘积阶数的群 | [[coxeter-system]] |
| 有限秩 | \(\lvert S\rvert<\infty\)；群本身可以无限 | [[coxeter-system]] |
| 长度 \(\ell\)、约化表达式 | 写成生成元乘积的最少个数，以及达到它的写法 | [[length-reduced-word]] |
| 右下降集 \(D_R(w)\) | 使 \(\ell(ws)<\ell(w)\) 的生成元 \(s\) | [[descent-set]] |
| 正权函数 \(L\) | 长度可加时可加，\(L(s)>0\)；奇数标号两端同权 | [[weight-function]] |
| 等参数 | \(L=\ell\) | [[weight-function]] |
| Hecke 代数 \(\mathcal H\) | \(\mathbb Z[v,v^{-1}]\) 上以 \(T_w\) 为基、\(T_s^2=\xi_sT_s+1\) 的代数 | [[hecke-algebra]] |
| \(\xi_s\) | \(v^{L(s)}-v^{-L(s)}\)，一次删除带来的因子 | [[hecke-multiplication-rule|乘法规则]] |
| 结构常数 \(f_{x,y,z}\) | \(T_xT_y\) 中 \(T_z\) 的系数 | [[structure-constants-f]] |
| 删除展开 | 逐个右乘生成元、降长时可以删除字母的展开方式 | [[deletion-expansion]] |
| bound，有界 | 使所有 \(\deg_vf_{x,y,z}\le N\) 的 \(N\)；存在这样的 \(N\) | [[boundedness-property]] |
| 标准抛物子群 \(W_I\) | 由 \(I\subseteq S\) 生成的子群 | [[parabolic-subgroup]] |
| 球形子集 | 使 \(W_I\) 有限的 \(I\) | [[spherical-subset]] |
| 最长元 \(w_I\) | 有限 \(W_I\) 中唯一的长度最大元 | [[spherical-subset]] |
| \(N_L(W)\)，\(N(W)\) | 球形 \(I\) 上 \(L(w_I)\)（等参数时 \(\ell(w_I)\)）的最大值 | [[nlw-candidate|候选最优界 \(N_L(W)\)]] |
| KL 基 \(c_w\) | bar 不变、与 \(T_w\) 只差 \(v^{-1}\mathbb Z[v^{-1}]\) 系数项的基 | [[kl-basis]] |
| \(h_{x,y,z}\) | \(c_xc_y\) 中 \(c_z\) 的系数 | [[kl-structure-constants]] |
| \(a\)-函数 | \(a(z)=\max_{x,y}\deg_vh_{x,y,z}\) | [[a-function]] |
| 胞腔 | KL 基乘法中“出现”关系生成的预序的等价类 | [[cells]] |
| \(N'_L(W)\) | Chen–Hu 证明的界 \(N'(W)\max_sL(s)\)，一般大于 \(N_L(W)\) | [[intersecting-invariant|\(N'(W)\) 与 \(N'_L(W)\)]] |
| \(W^I\)，\({}^IW\) | 最短左、右陪集代表 | [[coset-representatives]] |
| 最大球形 sandwich | 猜想的一个必要条件：\(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\) | [[sandwich-necessary]] |
