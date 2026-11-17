## 陈述

设 \(W\) 有限，\(w_0\) 为最长元，\(L\) 为任意正权函数。则

1. \(N_L(W)=L(w_0)\)：对任意 \(I\subseteq S\)，\(w_0=w_I\cdot(w_Iw_0)\) 长度可加，故 \(L(w_I)\le L(w_0)\)，且 \(I=S\) 时取等。
2. \(L(w_0)\) 是 bound（Lusztig 2003 Lemma 13.3），因此 [[lusztig-conjecture-13-4]] 在有限型成立。
3. 它是最小 bound：\(\deg f_{w_0,w_0,w_0}=L(w_0)\)（[[nlw-lower-bound]]）。在 KL 基一侧，\(a(w_0)=L(w_0)\)，且 \(w\ne w_0\) 时 \(a(w)<L(w_0)\)（Prop. 13.8）。

## 直观理解

两种一行证明：

- Lusztig 的证明：\(f_{x,y,z}=\tau(T_xT_yT_{z^{-1}})\)，其中 \(\tau(T_w)=\delta_{w,1}\)；Lemma 10.4(c) 给出 \(\tau(T_xT_yT_z)\in v^{M}\mathbb Z[v^{-1}]\)，\(M=\min\{L(x),L(y),L(z)\}\le L(w_0)\)。
- 用[[naive-degree-bound]]：删除展开中停留的位置都是 \(y\) 的约化字中的字母，所以 \(\deg f_{x,y,z}\le L(y)\le L(w_0)\)。

这一机制完全依赖“\(W\) 中元素的权有上界 \(L(w_0)\)”。\(W\) 无限时 \(L(y)\) 无界，平凡界失效，这正是一般问题的全部难点。

## 证据与范围

### 适用范围

全部有限 Coxeter 群（\(A_n,B_n,D_n,E_{6,7,8},F_4,H_3,H_4,I_2(m)\) 及其直积，见[[finite-coxeter-classification]]），任意正权。

### 与 Chen–Hu 方法的比较

Chen–Hu §5.1（等参数）：有限型中全部根超平面只有 \(|\mathfrak P|=|\Phi^+|=N(W)\) 个，所以任何[[intersecting-set|相交集]]都不超过 \(N(W)\)，得 \(N'(W)=N(W)\)。但加权时他们的显式界是 \(N'_L(W)=N'(W)\cdot L_m=N(W)\cdot L_m\)（定义见 Chen–Hu §1.2），可能大于 \(L(w_0)\)。例如（本页的计算） \(B_2\) 取 \(L(s)=1\)、\(L(t)=2\)，有 \(N'_L=8\)，而 \(N_L=6\)。Remark 5.2 称经更细致的验证，该方法在有限型对任意权也能给出 \(N_L(W)\)，细节省略。

### 例子

\(A_2\) 等参数：\(T_{w_0}^2\) 中 \(T_{w_0}\) 的系数为 \(\xi^3+\xi\)，次数 \(3=L(w_0)\)。\(B_2\) 中 \(\deg f_{w_0,w_0,w_0}=2L(s)+2L(t)\)。

### 为什么不能直接推广

有限型的证明只用了整体上界 \(L(y)\le L(w_0)\)。无限群（包括 Example 5.3）中不存在这样的上界，必须说明长乘积中可实现的停留总能被某个有限块的 \(L(w_I)\) 吸收。后续各类结果都是在为这一点寻找不同的“充入”机制。

## 在本问题中的作用

- 它是所有推广的起点：\(N_L(W)\) 就是把各个有限块 \(W_I\) 上这个最优界取最大值。
- 有限块内部的结论会在无限情形的证明中被反复调用。例如 Xi 2012 Lemma 2.7：\(w,u\) 在有限二面体抛物子群 \(P\) 中时，\(\deg f_{w,u,v}\le\ell(v)\)，且 \(v\notin P\) 时 \(f_{w,u,v}=0\)。
- 对有限群，[[exact-verifier|精确验证器]]可以穷尽全部 \(x,y\)，构成具体输入上的完整检验。

## 出处

- Lusztig 2003（arXiv v2）Lemma 10.4，Lemma 13.3，Prop. 13.8。
- Lusztig 1985 Lemma 7.4（\(\deg\le\min\{\ell(x),\ell(y),\ell(z)\}\)，等参数）；Li–Shi 2019 Lemma 2.1(2)–(3)。
- Chen–Hu v10 §1.1（“Clearly, \((W,S,L)\) is bounded if \(W\) is finite … see Lemma 13.3”），§5.1，Remark 5.2。
- Xi 2012 Lemma 2.7。
