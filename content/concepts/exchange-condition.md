## 陈述

设 \((W,S)\) 是 Coxeter 系统，\(w=s_1s_2\cdots s_k\) 是约化表达式，\(T=\bigcup_{u\in W}uSu^{-1}\) 是 [[reflections]] 集。

1. **交换条件**（exchange condition）。若 \(s\in S\) 且 \(\ell(ws)<\ell(w)\)，则存在 \(i\) 使
\[
ws=s_1\cdots\widehat{s_i}\cdots s_k,
\]
即 \(w=s_1\cdots\widehat{s_i}\cdots s_ks\)。左边的版本：若 \(\ell(sw)<\ell(w)\)，则 \(sw=s_1\cdots\widehat{s_i}\cdots s_k\)（Lusztig 2003 Proposition 1.7）。
2. **强交换条件**（strong exchange）。对 \(t\in T\)：\(\ell(tw)<\ell(w)\) 当且仅当 \(t=s_1\cdots s_{i-1}s_is_{i-1}\cdots s_1\) 对某个 \(i\) 成立；此时 \(tw=s_1\cdots\widehat{s_i}\cdots s_k\)（Lusztig 2003 Lemma 2.2）。
3. **删除条件**（deletion condition）。若字 \(s_1\cdots s_k\) 不是约化的，则存在 \(i<j\) 使 \(s_1\cdots s_k=s_1\cdots\widehat{s_i}\cdots\widehat{s_j}\cdots s_k\)。因此任意字都含有一个表示同一元素的约化子字（Lusztig 2003 Lemma 9.1）。
4. **刻画**。设群 \(W\) 由对合组成的集合 \(S\) 生成，则以下等价：\((W,S)\) 是 Coxeter 系统；\((W,S)\) 满足交换条件；\((W,S)\) 满足删除条件。

## 直观理解

右乘 \(s\) 使 \(w\) 变短时，相当于在 \(w\) 的任意一个约化字里恰好“抵消”掉一个字母——但不一定是最后一个字母。降长总能由“删去某个字母”来见证。

## 例子

在 \(A_2\) 中取 \(w=sts\)，右乘 \(t\)：\(wt=stst=(st)^2=ts\)，长度 2 \(<3\)。交换条件找到的是**第一个**字母：\(\widehat{s}\,ts=ts\)。用排列核对：\(sts=(13)\)，\((13)(23)=(132)=(23)(12)=ts\)。

无限二面体群中，\(w=stst\) 右乘 \(t\) 得 \(sts\)，被删去的只能是最后一个字母，因为约化字唯一。

## 在本问题中的作用

- [[hecke-multiplication-rule]] 与 [[deletion-expansion]]：\(ws<w\) 时 \(T_wT_s=T_{ws}+\xi_sT_w\)。选择 \(\xi_sT_w\) 分支就是“删去字母 \(s\)”，所以展开项写成 \(z_I=xs_1\cdots\widehat{s_{i_1}}\cdots\widehat{s_{i_p}}\cdots s_k\)（Chen–Hu v10 §1.2）。
- [[matsumoto-theorem]] 的证明以交换条件为工具（Lusztig 2003 Theorem 1.9 用到 Proposition 1.7）。
- 强交换条件说明 \(\{t\in T:\ell(tw)<\ell(w)\}\) 恰有 \(\ell(w)\) 个元素，并推出 [[bruhat-order]] 的子词性质（Lusztig 2003 Proposition 2.4）。
- 附录 A 的 Lemma A.1 用的是它的根版本：\(wr<w\iff w\alpha_r\in\Phi^-\)（\(r\in T\)），见 [[appendix-a-bruhat-paths]]。
- [[forbidden-prefix-lemmas]] 的证明反复使用交换条件。

## 出处

- Lusztig 2003 Proposition 1.7、Lemma 2.2、Lemma 9.1。
- Björner–Brenti 2005 §1.4–1.5（强交换、交换、删除性质及其刻画）。
- Humphreys 1990 §1.7（有限反射群）、§5.8（强交换条件）。
