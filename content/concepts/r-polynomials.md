## 定义

设 \((W,S,L)\) 是带权 Coxeter 系统，记号同 [[hecke-algebra]]：\(\xi_s=v^{L(s)}-v^{-L(s)}\)，\(T_s^{-1}=T_s-\xi_s\)。[[bar-involution]] 把 \(T_w\) 送到 \(\overline{T_w}=T_{w^{-1}}^{-1}\)。Lusztig 2003 §4.3 把它在标准基下写成

\[
\overline{T_w}=\sum_{y\in W}\overline{r_{y,w}}\,T_y,\qquad r_{y,w}\in\mathcal A=\mathbb Z[v,v^{-1}],
\]

\(r_{y,w}\) 称为 **R-多项式**（R-polynomials）。注意 bar 写在系数上，所以 \(r_{1,s}=\xi_s\)，而 \(\overline{T_s}\) 中 \(T_1\) 的系数是 \(-\xi_s\)。

性质（Lusztig 2003 Lemma 4.4–Proposition 4.7、§4.9）：

1. \(r_{w,w}=1\)；\(r_{y,w}\ne0\) 仅当 \(y\le w\)（[[bruhat-order]]）。
2. **递推**：若 \(sw<w\)，则
\[
r_{y,w}=\begin{cases}r_{sy,sw}, & sy<y,\\ r_{sy,sw}+\xi_s\,r_{y,sw}, & sy>y.\end{cases}
\]
推导：\(\overline{T_w}=T_s^{-1}\,\overline{T_{sw}}=(T_s-\xi_s)\sum_y\overline{r_{y,sw}}\,T_y\)，用 \(T_sT_y=T_{sy}\)（\(sy>y\)）或 \(T_{sy}+\xi_sT_y\)（\(sy<y\)）比较系数，再取 bar（\(\overline{\xi_s}=-\xi_s\)）。右侧版本同理：若 \(ws<w\)，把上式中的 \(sy,sw\) 换成 \(ys,ws\)。
3. \(\overline{r_{y,w}}=(-1)^{\ell(y)+\ell(w)}r_{y,w}\)；\(\sum_y\overline{r_{x,y}}\,r_{y,z}=\delta_{x,z}\)（bar 是对合）；\(r_{y^{-1},w^{-1}}=r_{y,w}\)。
4. 若所有 \(L(s)>0\) 且 \(y\le w\)，则 \(r_{y,w}=v^{L(w)-L(y)}+(\text{更低次项})\)。

由递推归纳，\(r_{y,w}\) 是诸 \(\xi_s\) 的非负整系数多项式。

## 直观理解

把 \(w\) 的约化字代入，\(\overline{T_w}=(T_{s_1}-\xi_{s_1})\cdots(T_{s_q}-\xi_{s_q})\)。展开时每个因子要么保留字母 \(s_i\)，要么换成 \(-\xi_{s_i}\)，即删掉这个字母。所以只会出现 \(w\) 的子词，再用二次关系化简后仍落在 \([e,w]\) 中。这就是 \(r_{y,w}\) 只在 \(y\le w\) 时非零的原因。R-多项式记录 bar 让 \(T_w\) 偏离了多少；[[kl-basis]] 要做的，就是用更低的项把这个偏离补平。

## 例子

**秩 1**：\(\overline{T_s}=T_s-\xi_s\)，所以 \(r_{s,s}=1\)，\(r_{1,s}=\xi_s=v^{L(s)}-v^{-L(s)}\)（Lusztig 5.5）。

**A₂**，等参数，\(\xi=v-v^{-1}\)。行为 \(y\)，列为 \(w\)，空格为 0（LeanProver 脚本直接展开 \(\overline{T_w}\) 得到）：

| \(y\backslash w\) | \(e\) | \(s\) | \(t\) | \(st\) | \(ts\) | \(sts\) |
|---|---|---|---|---|---|---|
| \(e\) | \(1\) | \(\xi\) | \(\xi\) | \(\xi^2\) | \(\xi^2\) | \(\xi^3+\xi\) |
| \(s\) | | \(1\) | \(0\) | \(\xi\) | \(\xi\) | \(\xi^2\) |
| \(t\) | | | \(1\) | \(\xi\) | \(\xi\) | \(\xi^2\) |
| \(st\) | | | | \(1\) | \(0\) | \(\xi\) |
| \(ts\) | | | | | \(1\) | \(\xi\) |
| \(sts\) | | | | | | \(1\) |

用递推验证唯一的非单项式：取 \(s\)（\(s\cdot sts=ts<sts\)），\(y=e\) 时 \(sy>y\)，所以
\[
r_{e,sts}=r_{s,ts}+\xi\,r_{e,ts}=\xi+\xi^3=v^3-2v+2v^{-1}-v^{-3}.
\]

**经典记号**（等参数）。Kazhdan–Lusztig 1979 取 \(q=v^2\)、\(\tilde T_w=v^{\ell(w)}T_w\)、\(\varepsilon_y=(-1)^{\ell(y)}\)，由 \(\tilde T_{w^{-1}}^{-1}=\varepsilon_wq^{-\ell(w)}\sum_y\varepsilon_yR_{y,w}(q)\tilde T_y\) 定义 \(R_{y,w}\in\mathbb Z[q]\)。代入后得到（本页推导，脚本在 A₂、\(I_2(m)\)、\(S_4\) 中逐项核对）
\[
r_{y,w}=v^{\ell(y)-\ell(w)}R_{y,w}(v^2),
\]
与 \(p_{y,w}=v^{\ell(y)-\ell(w)}P_{y,w}(v^2)\) 形式相同。例如 \(R_{e,s}=q-1\)，\(R_{e,sts}=(q-1)(q^2-q+1)\)。

## 在本问题中的作用

R-多项式是 KL 基存在性证明的核心输入。Lusztig Theorem 5.2 对 \(\ell(w)-\ell(x)\) 归纳，构造 \(u_x\in v^{-1}\mathbb Z[v^{-1}]\)，使

\[
\overline{u_x}-u_x=a_x:=\sum_{x<y\le w}r_{x,y}\,u_y .
\]

由性质 3 与归纳假设，\(\overline{a_x}=-a_x\)，所以取 \(u_x=-(a_x\text{ 的负次数部分})\) 即可，然后令 \(c_w=\sum_yu_yT_y\)。例：\(w=s\) 时 \(a_1=\xi_s\)，得 \(u_1=v^{-L(s)}\)，即 \(c_s=T_s+v^{-L(s)}\)。A₂ 中 \(w=st\)、\(x=e\) 时，\(a_e=2\xi v^{-1}+\xi^2=v^2-v^{-2}\)，得 \(u_e=v^{-2}\)，与 KL 基页中的 \(c_{st}\) 一致。

同样，\(p_{y,w}\) 的最低次项 \(v^{-L(w)+L(y)}\)（从而 \(c_w\) 的支撑恰为 \([e,w]\)）是从性质 4 推出的（Lusztig Proposition 5.4）。KL 基接着定义 [[kl-structure-constants]]、[[a-function]] 与胞腔，所以 KL 基一侧的对象都以 R-多项式为起点。Chen–Hu 的证明只在标准基上工作，不计算 \(r_{y,w}\)。

## 常见误区

- bar 的位置：若写成 \(\overline{T_w}=\sum_y r'_{y,w}T_y\)，则 \(r'_{y,w}=\overline{r_{y,w}}=(-1)^{\ell(w)-\ell(y)}r_{y,w}\)，符号会差。引用递推公式前先确认约定。
- R-多项式不是 KL 多项式：\(r_{y,w}\) 的首项是正次数 \(v^{L(w)-L(y)}\)，而 \(p_{y,w}\in v^{-1}\mathbb Z[v^{-1}]\)。A₂ 中所有 \(P_{y,w}=1\)，但 \(r_{e,sts}\) 并不平凡。
- 本页的经典 \(R_{y,w}(q)\) 只对等参数定义；不等参数时用 Lusztig 的 \(r_{y,w}\)，例如 \(r_{1,s}=v^{L(s)}-v^{-L(s)}\)。

## 出处

- Lusztig 2003, §4.3、Lemma 4.4（递推）、Lemma 4.5、Lemma 4.6、Proposition 4.7、§4.9(a)、Theorem 5.2 的证明、§5.3、Proposition 5.4、§5.5。
- Kazhdan–Lusztig, Invent. Math. 53 (1979) §2（经典 \(R_{y,w}(q)\)）。
- Björner–Brenti 2005 第 5 章（§5.1 的 R-多项式递推）。
- LeanProver 脚本 `scripts/verify_kl_examples.py`（A₂ 表、递推、对称性、与经典 \(R_{y,w}\) 的换算）。
