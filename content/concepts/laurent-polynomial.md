## 内容

\(\mathcal A=\mathbb Z[v,v^{-1}]\) 是整系数 Laurent 多项式环（Laurent polynomial），元素为有限和 \(f=\sum_{n\in\mathbb Z}a_nv^n\)，\(a_n\in\mathbb Z\)。对 \(f\ne0\)，最高 \(v\)-次数（degree）为

\[
\deg f=\max\{n:a_n\ne0\},
\]

约定 \(\deg0=-\infty\)。基本规则：\(\deg(fg)=\deg f+\deg g\)（\(\mathbb Z\) 无零因子，首项系数相乘不为零）；\(\deg(f+g)\le\max(\deg f,\deg g)\)，次数相等时可能相消而严格变小。

Lusztig 2003 §5.1 记 \(\mathcal A_{\le n}=\bigoplus_{m\le n}\mathbb Zv^m\)，特别地 \(\mathcal A_{\le0}=\mathbb Z[v^{-1}]\)。于是

\[
\deg f\le N\iff v^{-N}f\in\mathbb Z[v^{-1}] .
\]

环对合 \(\overline{f}(v)=f(v^{-1})\) 是 [[bar-involution]] 的系数部分。

## 直观理解

有界性问题只看 \(v\) 的最高次幂。“\(v^{-N}f\in\mathbb Z[v^{-1}]\)”只是“\(\deg f\le N\)”的紧凑写法。

## 例子

- \(\xi_s=v^{L(s)}-v^{-L(s)}\)：\(\deg\xi_s=L(s)\)，且 \(\overline{\xi_s}=-\xi_s\)。
- 乘积 \(\xi_{s_1}\cdots\xi_{s_p}\) 的次数为 \(\sum_iL(s_i)\le p\max_sL(s)\)。
- 相消：\((v-v^{-1})+(-v+1)=1-v^{-1}\)，次数从 1 降到 0。求和可能降低次数，但不会升高。

## 在本问题中的作用

- [[structure-constants-f]] \(f_{x,y,z}\in\mathcal A\)；[[boundedness-property]]：\(N\) 是 bound 当且仅当对所有 \(x,y,z\) 有 \(\deg f_{x,y,z}\le N\)（Lusztig 2003 §13.2）。
- [[deletion-expansion]]：每一项 \(\xi_I\) 的次数是 \(\sum_nL(s_{i_n})\le pL_m\)，求和不升次，所以只需一致地控制删除个数 \(p\)（Chen–Hu v10 §1.2）。这个论证只需要上界，不怕相消。
- 反过来要证明某个高次项**确实出现**，就必须排除相消。LeanProver 的 sandwich 必要性证明用的是展开系数关于 \(\xi\) 的非负性（项目报告 `maximal-spherical-sandwich.md`）。
- [[a-function]]：\(a(z)\) 是使 \(h_{x,y,z}\in v^{a(z)}\mathbb Z[v^{-1}]\) 对所有 \(x,y\) 成立的最小整数。

## 出处

- Lusztig 2003 §3.1（\(\mathcal A\) 与 \(v_s=v^{L(s)}\)）、§5.1（\(\mathcal A_{\le n}\)）、§13.2。
- Chen–Hu v10 §1.1–1.2。
