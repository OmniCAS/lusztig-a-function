## 定义

子集 \(I\subseteq S\) 称为球形的（spherical），如果标准抛物子群 \(W_I\) 有限。\(\varnothing\) 与单点集总是球形的。Chen–Hu 称之为“有限标准抛物子群”。

**定理**（Lusztig 2003 Lemma 9.8、§11.1–11.2）。设 \(I\) 球形，则 \(W_I\) 中存在唯一的长度最大元，记作 \(w_I\)（Lusztig 记作 \(w_0^I\)）。它满足：

1. **唯一性与刻画**：\(w_I\) 是 \(W_I\) 中唯一满足“\(I\) 的每个元素都是右下降”的元素，也是唯一满足“每个都是左下降”的元素。更一般地，若某个 \(w\in W_J\) 满足 \(J\subseteq D_R(w)\)，则 \(W_J\) 有限且 \(w=w_J\)（Lusztig 2003 Lemma 9.8 的证明）。
2. **在 \(W\) 中的下降集**：\(D_L(w_I)=D_R(w_I)=I\)。对 \(s\notin I\)，若 \(\ell(w_Is)<\ell(w_I)\)，由 [[exchange-condition]]，\(w_Is\) 等于 \(w_I\) 删去一个字母，落在 \(W_I\) 中，从而 \(s\in W_I\)，与 \(s\notin I\) 矛盾。
3. **长度互补**：对 \(v\in W_I\)，
\[
\ell(vw_I)=\ell(w_Iv)=\ell(w_I)-\ell(v).
\]
所以每个 \(v\in W_I\) 都是 \(w_I\) 的前缀和后缀，且在 Bruhat 序中 \(v\le w_I\)。
4. **对合**：\(w_I^{-1}=w_I\)（由长度相同与唯一性）。共轭 \(v\mapsto w_Ivw_I\) 把 \(I\) 映到 \(I\)，是 \(W_I\) 的图自同构，并保持权函数 \(L\)（Lusztig 2003 §11.2）。
5. **计数**：\(\ell(w_I)\) 等于 \(W_I\) 中反射的个数，也等于 \(W_I\) 的正根个数；\(N(w_I)\) 恰为 \(W_I\) 的全部正根。
6. **权**：\(L(w_I)=\sum_jL(s_j)\)，对 \(w_I\) 的任意约化字求和。

**陪集语言**：对 \(x\in W^I\)，\(xw_I\) 是陪集 \(xW_I\) 的最长元；\(w_I\) 的 cone type 是 \({}^IW\)（[[coset-representatives]]）。候选最优界是 \(N_L(W)=\max\{L(w_I):I\text{ 球形}\}\)。

判别：\(I\) 球形当且仅当 Coxeter 图在 \(I\) 上的每个连通分支都在 [[finite-coxeter-classification]] 的列表中，当且仅当 \(\operatorname{B}\) 限制在 \(\operatorname{span}\{\alpha_s:s\in I\}\) 上正定。

## 直观理解

\(w_I\) 把 \(W_I\) 的基本 chamber 整个翻到对面，恰好穿过 \(W_I\) 的每面墙一次。\(W_I\) 中所有元素都是它的“一段”，所以它在左右两边都“吃满”了 \(I\) 的全部下降。

## 例子

- \(I=\{s\}\)：\(w_I=s\)，\(\ell=1\)。
- \(A_1\times A_1\)（\(m_{st}=2\)）：\(w_I=st\)，\(\ell=2\)。
- \(A_2\)：\(w_I=sts=tst\)，\(\ell=3\)，\(D_L=D_R=\{s,t\}\)，作为排列是对换 \((13)\)。
- \(I_2(m)\)：\(w_I=sts\cdots\)（\(m\) 个字母），\(\ell=m\)；\(m\) 为偶数时 \(L(w_I)=\tfrac m2(L(s)+L(t))\)，奇数时 \(L(w_I)=mL(s)\)。
- \(A_3\)：\(w_0=s_1s_2s_1s_3s_2s_1\)，\(\ell=6\)；共轭 \(w_0\) 交换 \(s_1\leftrightarrow s_3\)、固定 \(s_2\)（\(S_4\) 中 \(w_0\) 是反转排列 4321）。
- Chen–Hu Example 5.3：球形子集中长度最大的是 \(\{s_2,s_3,s_4\}\cong A_3\) 与 \(\{s_1,s_2\}\cong I_2(6)\)，长度都是 6，故 \(N(W)=6\)；\(\{s_1,s_2,s_3\}\cong\widetilde G_2\) 不是球形的。取 \(L(s_1)=a\)、\(L(s_2)=L(s_3)=L(s_4)=b\)，两者的权分别是 \(6b\) 与 \(3a+3b\)，\(N_L(W)=\max\{3a+3b,6b\}\)（项目报告 `example-5.3-finite-state-proof.md`）。

## 在本问题中的作用

- [[nlw-candidate]] 的定义；[[nlw-lower-bound]]：\(T_{w_I}^2\) 中 \(T_{w_I}\) 的系数次数恰为 \(L(w_I)\)（[[longest-element-square]]，证明用到“\(I\) 中每个字母都是 \(w_I\) 的右下降”），所以 \(N_L(W)\) 不能再小。
- [[sandwich-necessary]] 取 \(\ell(w_I)=N(W)\) 的 \(I\)，用到 \(D_R(w_I)=I\)、\(xw_I\) 是陪集最长元、\(\mathcal{T}(w_I)={}^IW\)。[[sandwich-cone-type]] 的 gate 表述是：\(w_I\) 是右下降集恰为 \(I\) 的唯一最短 cone-type 代表。
- [[finite-stabilizer]]：\(I\) 球形时面 \(C_I\) 落在 \(U^\circ\) 中。
- [[large-label-tail]]：秩 4、最大有限标号 \(M\) 很大时，达到 \(N(W)\) 的 \(I\) 只能是 \(I_2(M)\)、\(A_1\times I_2(M)\) 或并列的 \(A_1\times I_2(M-1)\)。

## 常见误区

- “按包含关系极大的球形子集”不等于“\(\ell(w_I)=N(W)\)”。仿射 \(\widetilde C_2\)（\(m_{12}=m_{23}=4\)、\(m_{13}=2\)）中 \(\{s_1,s_3\}\) 按包含关系极大，但 \(\ell(w_I)=2<N(W)=4\)，sandwich 在这里失败（项目报告 `maximal-spherical-sandwich.md`）。
- \(w_I\) 作为 \(W\) 的元素，下降集恰为 \(I\)，不会更大。
- 记号：Lusztig 2003 写 \(w_0^I\)，Chen–Hu 写 \(w_I\)；Björner–Brenti 的 \(w_J\) 有时指抛物分量而非最长元。

## 出处

- Lusztig 2003 Lemma 9.8、§11.1–11.2、§13.4。
- Björner–Brenti 2005 第 2 章（最长元的性质）。
- Chen–Hu v10 §1.1（\(N_L(W)\) 的定义）、§5（\(N(W)\)）、Example 5.3。
- 项目报告 `maximal-spherical-sandwich.md`、`example-5.3-finite-state-proof.md`。
