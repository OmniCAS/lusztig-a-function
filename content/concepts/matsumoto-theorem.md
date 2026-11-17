## 陈述

（Matsumoto 1964，Tits 1969）设 \((W,S)\) 是 Coxeter 系统，\(w\in W\)。\(w\) 的任意两个约化表达式可以通过有限次**辫子变换**互相转换：把连续的一段 \(\underbrace{sts\cdots}_{m_{st}}\) 换成 \(\underbrace{tst\cdots}_{m_{st}}\)（\(s\ne t\)，\(m_{st}<\infty\)）。不需要使用 \(ss\to e\) 这类删减。

Lusztig 2003 的表述（§1.8、Theorem 1.9）：把全部约化字作为图 \(X\) 的顶点、辫子变换作为边，则表示同一元素的约化字落在同一个连通分支中。

**推论**。若映射 \(\varphi:S\to M\)（\(M\) 是幺半群）满足辫子关系，则 \(\varphi(w):=\varphi(s_1)\cdots\varphi(s_q)\)（\(w=s_1\cdots s_q\) 约化）与约化字的选取无关。特别地：

- \(T_w=T_{s_1}\cdots T_{s_q}\) 良定义（Lusztig 2003 §3.2）；
- \(w\) 的支撑集 \(\operatorname{supp}(w)\)（约化字中出现的字母）良定义（Lusztig 2003 §9.2）。

## 直观理解

同一元素的所有约化字连成一张图，只用秩 2 的局部改写就能走遍。全局的“相等”由局部的“辫子”生成。

## 例子

- \(A_2\)：\(sts=tst\)，一次辫子变换。
- \(A_3\)（\(m_{12}=m_{23}=3\)，\(m_{13}=2\)）的最长元有 16 个约化字。一条变换链：
\[
s_1s_2s_1s_3s_2s_1\to s_2s_1s_2s_3s_2s_1\to s_2s_1s_3s_2s_3s_1\to s_2s_1s_3s_2s_1s_3\to s_2s_3s_1s_2s_1s_3\to s_2s_3s_2s_1s_2s_3\to s_3s_2s_3s_1s_2s_3,
\]
其中 \(s_1s_3\leftrightarrow s_3s_1\) 是 \(m=2\) 的辫子变换。
- 无限二面体群：约化字唯一，没有辫子变换。
- 反例提醒：\(ss\) 与空字表示同一元素，但 \(ss\) 不是约化字，定理不涉及它。

## 在本问题中的作用

- [[hecke-algebra]]：\(T_w\) 良定义，因而 \(\{T_w\}\) 是基，[[structure-constants-f]] \(f_{x,y,z}\) 良定义。
- [[weight-function]]：\(m_{st}\) 为奇数时，辫子变换 \(sts\cdots\to tst\cdots\) 改变 \(s\) 与 \(t\) 的出现次数，所以要使 \(L(w)=\sum_iL(s_i)\) 与约化字无关，必须 \(L(s)=L(t)\)（Lusztig 2003 §3.1）。
- 支撑集良定义给出 \(W_I=\{w:\operatorname{supp}(w)\subseteq I\}\)（[[parabolic-subgroup]]），LeanProver 的 [[parabolic-heredity]] 就用到 \(\operatorname{supp}x\)、\(\operatorname{supp}y\)。
- Chen–Hu 的删除展开固定 \(y\) 的一个约化字；删除序列的集合依赖这个选择，但最终的 \(T_xT_y\) 不依赖。

## 出处

- Lusztig 2003 §1.8、Theorem 1.9、§3.1–3.2、§9.2。
- Björner–Brenti 2005 Theorem 3.3.1（word property）。
