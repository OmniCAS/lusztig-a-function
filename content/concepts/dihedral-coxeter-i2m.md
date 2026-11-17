## 内容

\(I_2(m)\) 是秩 2 的 Coxeter 系统：\(S=\{s,t\}\)，\(m_{st}=m\in\{2,3,\dots\}\cup\{\infty\}\)，作为群就是 [[dihedral-group]]。特例：\(I_2(2)=A_1\times A_1\)，\(I_2(3)=A_2\)，\(I_2(4)=B_2\)，\(I_2(6)=G_2\)，\(I_2(\infty)=\widetilde A_1\)（无限二面体群）。

记 \(1_k=sts\cdots\)、\(2_k=tst\cdots\)（各 \(k\) 个字母）。基本事实（Lusztig 2003 Corollary 1.4、§3.1、第 7 章）：

- **元素与长度**：\(m<\infty\) 时元素为 \(1_k,2_k\ (0\le k\le m)\)，只有 \(1_0=2_0=e\) 与 \(1_m=2_m\) 重合，\(|W|=2m\)，\(\ell(1_k)=\ell(2_k)=k\)。\(m=\infty\) 时只有 \(1_0=2_0\)，长度无界。
- **最长元**：\(w_0=1_m=2_m\)，\(\ell(w_0)=m\)，\(D_L(w_0)=D_R(w_0)=\{s,t\}\)；其余非单位元的右下降集都只有一个元素。
- **反射**：恰为奇数长度的元素，共 \(m\) 个；几何表示中的正根也是 \(m\) 个。
- **Bruhat 序**：\(u<w\iff\ell(u)<\ell(w)\)。
- **几何表示**：\(\operatorname{B}(\alpha_s,\alpha_t)=-\cos(\pi/m)\)（\(m=\infty\) 时为 \(-1\)），\(m<\infty\) 时正定。
- **权函数**：\(m\) 为奇数时 \(s,t\) 共轭，必须 \(L(s)=L(t)\)；\(m\) 为偶数或 \(\infty\) 时 \(L(s),L(t)\) 可以任取正整数。
- **候选界**：
\[
N_L(I_2(m))=\begin{cases}\tfrac m2\big(L(s)+L(t)\big),&m\text{ 偶},\\ m\,L(s),&m\text{ 奇},\\ \max\{L(s),L(t)\},&m=\infty .\end{cases}
\]
\(m=\infty\) 时球形子集只有 \(\varnothing,\{s\},\{t\}\)。Lusztig 2003 §13.4 对这一情形写出了 \(T_xT_y\) 的显式公式，确认 \(\max\{L(s),L(t)\}\) 是 bound。

## 直观理解

两面夹角为 \(\pi/m\) 的镜子。一切都能手算，是“球形 core”的原型：最长元是左右两个生成元都能剥掉的唯一元素。

## 例子

- \(B_2\)（\(m=4\)）：元素 \(e,s,t,st,ts,sts,tst,stst=tsts\)；反射 \(s,t,sts,tst\)；取 \(L(s)=a\)、\(L(t)=b\)，\(L(w_0)=2a+2b\)。
- \(I_2(2)\)：\(s,t\) 交换，\(T_{st}^2=T_s^2T_t^2=(T_e+\xi_sT_s)(T_e+\xi_tT_t)=T_e+\xi_sT_s+\xi_tT_t+\xi_s\xi_tT_{st}\)。\(T_{st}\) 的系数 \(\xi_s\xi_t\) 次数为 \(L(s)+L(t)=L(w_0)\)，这是 [[longest-element-square]] 的最小例子。

## 在本问题中的作用

- 任意两个生成元生成的抛物子群都是 \(I_2(m_{st})\)；辫子关系来自这里。
- [[dihedral-criterion]]：两个反射生成二面体反射子群，有限当且仅当 \(|\operatorname{B}|<1\)。
- [[large-label-tail]]：秩 4、最大有限标号 \(M\ge17\) 时，达到 \(N(W)\) 的 core 只能是 \(I_2(M)\)、\(A_1\times I_2(M)\)，或与 \(A_1\times I_2(M-1)\) 并列（主项目报告 `large-label-tail-maximizer-reduction.md`）。LeanProver 需要对 \(M\) 一致的证书。
- Example 5.3 的一个最大 core 是 \(\{s_1,s_2\}\cong I_2(6)\)；LeanProver 还对 \(6\le m\le12\) 的七个 \(I_2(m)\) 双翼系统做了全长度判定（项目报告 `example-5.3-finite-state-proof.md`）。
- Lusztig 2003 第 7 章在 \(I_2(m)\) 上计算不等参数的 KL 基，是不等参数现象的原型。

## 出处

- Humphreys 1990 §1.1。
- Lusztig 2003 Corollary 1.4、§3.1、第 7 章、§13.4。
- 主项目报告 `large-label-tail-maximizer-reduction.md`；项目报告 `example-5.3-finite-state-proof.md`。
