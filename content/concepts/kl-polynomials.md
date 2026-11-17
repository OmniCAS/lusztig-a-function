## 定义

取等参数 \(L=\ell\)，用 Kazhdan–Lusztig 1979 的记号：\(q=v^2\)，\(\tilde T_w=v^{\ell(w)}T_w\)，于是 \((\tilde T_s-q)(\tilde T_s+1)=0\)（见 [[hecke-algebra]]）。KL 1979 Theorem 1.1：对每个 \(w\in W\)，存在唯一的 bar 不变元

\[
C'_w=q^{-\ell(w)/2}\sum_{y\le w}P_{y,w}(q)\,\tilde T_y,\qquad P_{w,w}=1,\qquad \deg P_{y,w}\le\frac{\ell(w)-\ell(y)-1}{2}\ \ (y<w),
\]

其中 \(\le\) 是 [[bruhat-order]]，\(P_{y,w}\in\mathbb Z[q]\) 称为 **Kazhdan–Lusztig 多项式**；\(y\not\le w\) 时令 \(P_{y,w}=0\)。\(C'_w\) 就是 Lusztig 的 \(c_w\)，换算为 \(p_{y,w}=v^{\ell(y)-\ell(w)}P_{y,w}(v^2)\)（[[kl-basis]]）。次数界等价于 \(p_{y,w}\in v^{-1}\mathbb Z[v^{-1}]\)。

性质：

1. \(y\le w\) 时 \(P_{y,w}(0)=1\)（Lusztig 5.4(a)）；\(P_{y^{-1},w^{-1}}=P_{y,w}\)；若 \(sw<w\)，则 \(P_{y,w}=P_{sy,w}\)（Lusztig 5.6(a)、6.6(c)）。由次数界，\(y\le w\) 且 \(\ell(w)-\ell(y)\le2\) 时 \(P_{y,w}=1\)。
2. 与 [[r-polynomials]] 的关系：\(q^{\ell(w)-\ell(y)}P_{y,w}(q^{-1})=\sum_{y\le z\le w}R_{y,z}(q)P_{z,w}(q)\)。这是“\(C'_w\) bar 不变”逐项比较系数的结果，即 Lusztig 5.3 的经典形式；它连同次数界唯一决定 \(P_{y,w}\)。
3. \(\mu(y,w)\) 定义为 \(P_{y,w}\) 中 \(q^{(\ell(w)-\ell(y)-1)/2}\) 的系数（长度差为偶数时为 0），也就是 \(p_{y,w}\) 中 \(v^{-1}\) 的系数（Lusztig 6.5）。
4. **递推**（KL 1979 §2）：设 \(sw<w\)，\(w'=sw\)；\(sy<y\) 时 \(c=1\)，否则 \(c=0\)。则
\[
P_{y,w}=q^{1-c}P_{sy,w'}+q^{c}P_{y,w'}-\sum_{z<w',\ sz<z}\mu(z,w')\,q^{(\ell(w)-\ell(z))/2}P_{y,z}.
\]
它等价于 \(c_sc_{w'}=c_w+\sum_{z<w',\,sz<z}\mu(z,w')\,c_z\)（Lusztig Theorem 6.6(a)）。
5. **非负性**：\(P_{y,w}\) 的系数都 \(\ge0\)。Weyl 群情形由 Kazhdan–Lusztig 1980 证明：系数是 Schubert 簇局部交上同调的维数。任意 Coxeter 群由 Elias–Williamson 2014 用 Soergel 双模证明。

## 直观理解

\(c_s c_{w'}\) 是 bar 不变的，首项为 \(T_w\)。但它可能在某些 \(T_z\) 上有 \(v^0\) 项，违反 \(v^{-1}\mathbb Z[v^{-1}]\) 条件；这些 \(v^0\) 项恰是 \(\mu(z,w')\)，减去 \(\mu(z,w')c_z\) 就修正了。所以 \(\mu\) 是递推中唯一需要“纠错”的数据。\(P_{y,w}\ne1\) 说明 \(c_w\) 偏离了最朴素的猜测 \(\sum_{y\le w}v^{\ell(y)-\ell(w)}T_y\)。

## 例子

**二面体群**（含 A₂，等参数）：对所有 \(y\le w\) 都有 \(P_{y,w}=1\)（Lusztig Proposition 7.3；LeanProver 脚本在 \(m=3,\dots,8\) 核对）。因此 \(\mu(y,w)\ne0\) 当且仅当 \(y<w\) 且 \(\ell(w)-\ell(y)=1\)。

**A₃ = \(S_4\)**（\(s_i=(i,i{+}1)\)）。脚本算出全部 \(P_{y,w}\)：\(P_{y,w}\ne1\) 的 \(y\le w\) 恰有 6 对，值都是 \(1+q\)：

- \(w=s_2s_1s_3s_2\)（单行记号 3412），\(y\in\{e,\,s_2\}\)；
- \(w=s_1s_2s_3s_2s_1\)（4231），\(y\in\{e,\,s_1,\,s_3,\,s_1s_3\}\)。

手算 \(P_{s_2,w}\)，\(w=s_2s_1s_3s_2\)：取 \(s=s_2\)，\(w'=s_1s_3s_2\)，\(c=1\)。\(P_{s_2,w'}=1\)（长度差 2）；\(P_{e,w'}=P_{s_1,w'}=1\)（性质 1，取 \(s_1\in D_L(w')\)，再用长度差 2）。修正项要求 \(z<w'\)、\(s_2z<z\) 且长度差为奇数，而 \(w'\) 下方长度为 2 的元素 \(s_1s_3,s_1s_2,s_3s_2\) 都不以 \(s_2\) 为左下降，\(z=e\) 也不满足 \(s_2z<z\)。于是

\[
P_{s_2,w}=P_{e,w'}+q\,P_{s_2,w'}=1+q .
\]

长度差为 3，次数达到上界 1，所以 \(\mu(s_2,w)=1\)。\(P_{e,w}=P_{s_2,w}=1+q\) 由性质 1 得到（\(s_2w<w\)），但长度差为 4，\(\mu(e,w)=0\)。在 Lusztig 归一化下，\(p_{s_2,w}=v^{-1}+v^{-3}\)，\(p_{e,w}=v^{-2}+v^{-4}\)。

**不等参数没有正性**：\(B_2\)，\(L(s_1)=1\)，\(L(s_2)=2\)。Lusztig 7.4–7.6 的公式（7.8 证明中 \(m=4\) 的显式式子）给出 \(c_{s_2s_1s_2}\) 中
\[
p_{s_2,s_2s_1s_2}=v^{-3}-v^{-1},\qquad p_{e,s_2s_1s_2}=v^{-5}-v^{-3},
\]
系数有负号（脚本独立算出相同结果）。

## 在本问题中的作用

- 链条为：KL 多项式 → KL 基 → [[kl-structure-constants]] \(h_{x,y,z}\) → [[a-function]]。Lemma 13.5 只用到 \(p_{y,w}\in\mathbb Z[v^{-1}]\)，即次数界，不需要知道 \(P_{y,w}\) 的具体值。所以 Chen–Hu 对标准基的 bound 直接推出 \(a\) 有界（[[a-function-vs-degree]]）。
- 等参数下的正性 \(p_{y,w}\in\mathbb N[v^{-1}]\)（Lusztig §15.1）是验证 [[lusztig-p1-p15]] 的关键输入。它还给出 \(a(z)\le\ell(z)\)，无需有界假设（§15.2）。P1 中的 \(\Delta(z)\) 由 \(P_{e,z}\) 读出：\(\Delta(z)=\ell(z)-2\deg P_{e,z}\)，例如 \(\Delta(s_2s_1s_3s_2)=2\)。
- 不等参数时正性失效（上面的 \(B_2\) 例子），这是 P1–P15 在一般 \(L\) 下仍开放的原因之一。

## 常见误区

- \(P_{y,w}\) 与 \(p_{y,w}\) 归一化不同；“\(\deg P\le(\ell(w)-\ell(y)-1)/2\)”对应“\(p\) 只含负次数”。
- \(P_{y,w}\) 不只依赖长度差：\(S_4\) 中长度差为 3 的区间里，只有 \((s_2,\,s_2s_1s_3s_2)\) 与 \((s_1s_3,\,s_1s_2s_3s_2s_1)\) 给出 \(1+q\)。
- **组合不变性猜想**（Lusztig、Dyer 独立提出）断言 \(P_{y,w}\) 只依赖 Bruhat 区间 \([y,w]\) 作为偏序集的同构类。一般情形仍是开放问题，不能当作已知结论使用。

## 出处

- Kazhdan–Lusztig, Invent. Math. 53 (1979) §1（Theorem 1.1）、§2（递推）；Kazhdan–Lusztig, *Schubert varieties and Poincaré duality*, Proc. Sympos. Pure Math. 36 (1980)。
- Lusztig 2003, §5.3、Proposition 5.4、§5.6(a)、Corollary 6.5、Theorem 6.6、Proposition 7.3、§7.4–7.8、§15.1–15.2。
- Elias–Williamson, *The Hodge theory of Soergel bimodules*, Ann. of Math. 180 (2014)。
- Björner–Brenti 2005 第 5 章。
- LeanProver 脚本 `scripts/verify_kl_examples.py`（A₂、\(I_2(m)\)、\(S_4\) 的全部 \(P_{y,w}\)、递推与 \(\mu\)、\(B_2\) 不等参数例）。
