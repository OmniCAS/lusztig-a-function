## 内容

沿用 [[tang-prop-5-5|Proposition 5.5]] 的记号：\(D\) 是最大次数，\(f_{a,y,y}\) 达到 \(D\)，\(y\) 最短，\(y=u\,w\)，\(w=w_J\)。对 \(h\in W_J\) 令

\[
p_h=f_{a,u,uh},\qquad P=\sum_{h\in W_J}p_h\,T_h,
\]

这是 \(W_J\) 的 Hecke 代数里的一个元素。Tang 2026 §6 分五步得到 \(D\le L(w_J)\)：

1. **压缩**（Proposition 6.3）：\(T_a\) 在陪集 \(uW_J\) 上的作用就是在 \(W_J\) 的 Hecke 代数里左乘 \(P\)，只看落回陪集的部分：\(f_{a,uk,uh}=\sum_{h'}p_{h'}f_{h',k,h}\)（\(k,h\in W_J\)）。
2. **次数估计**（Proposition 6.3 的一部分，依据 Lemma 6.2 对 \(T_uT_hT_{u^{-1}}\) 系数的估计）：\(\deg p_h\le D-L(h)\)。来源是 \(T_yT_{y^{-1}}=T_uT_w^2T_{u^{-1}}\) 的展开，以及 \(\deg f_{w,w,h}=L(h)\)（Lemma 6.1）。
3. **满支撑**（Lemma 6.4）：有某个 \(h\) 使 \(\deg p_h=D-L(h)\)，并且这样的 \(h\) 的约化字用到 \(J\) 的每个字母。否则 \(h\in W_{I'}\)，\(I'\subsetneq J\)，那么 \(f_{a,u\,w_{I'},u\,w_{I'}}\) 的次数也是 \(D\)，而 \(u\,w_{I'}\) 比 \(y\) 短。这是证明里第二次用到 \(y\) 最短。
4. **取幂**（Lemma 6.5）：取 \(K=\ell(w)+1\)。对满支撑的 \(h\)，\(T_h^K\) 中 \(T_w\) 的系数首一、次数 \(K\,L(h)-L(w)\)：反复乘 \(h\) 时“升则走，降则留”，\(K\) 步之内必定到达最长元。由[[degree-no-cancellation|次数不相消]]，\(P^K\) 中 \(T_w\) 的系数次数至少
   \(K\bigl(D-L(h)\bigr)+K\,L(h)-L(w)=KD-L(w)\)。
5. **上界**（Proposition 6.6、Lemma 6.7）：\(P^K\) 中 \(T_w\) 的系数被 \(T_a^KT_u\) 中 \(T_{uw}\) 的系数控制（两者之差是正折叠多项式，见[[degree-no-cancellation|次数不相消]]；Lean 里用的是“零或首项系数为正”）。由[[closed-coefficient|迹的循环性]]和 \(u\,w\,u^{-1}\) 约化，后者等于 \(T_a^K\) 中 \(T_{uwu^{-1}}\) 的系数，次数至多 \((K-1)D\)：\(K\) 个因子相乘只做 \(K-1\) 次乘法，每次至多增加 \(D\)。

合起来

\[
KD-L(w)\le(K-1)D,\qquad\text{即}\qquad D\le L(w_J)\le N_L(W).
\]

## 直观理解

在一个有限的抛物子群里，最大次数一目了然：\(T_{w_J}\) 的系数在幂次中以 \(L(w_J)\) 的速度增长（[[longest-element-square]]）。压缩把 \(T_a\) 在 \(y\) 附近的作用搬进这个有限的世界：取 \(K\) 次幂，一边按“每次乘法至多增加 \(D\)”估计，另一边按“在 \(W_J\) 里走到最长元”估计，两者一比，多出来的 \(D\) 就被 \(L(w_J)\) 盖住了。

## 例子

**\(A_2\)，\(L=\ell\)**：\(y=a=w_0\)，\(u=e\)，\(J=S\)。\(p_h=f_{w_0,e,h}\)，只有 \(h=w_0\) 时为 1，所以 \(P=T_{w_0}\)。\(K=\ell(w_0)+1=4\)，\(h=w_0\) 满支撑，\(T_{w_0}^4\) 中 \(T_{w_0}\) 的系数次数是 \(4\cdot3-3=9\)；上界 \((K-1)D=3\cdot3=9\)。两边相等，\(D\le L(w_0)=3\)。

**\(\widetilde A_1\)，\(L=\ell\)**：\(D=1\)，\(y=a=s\)，\(u=e\)，\(J=\{s\}\)，\(P=T_s\)，\(K=2\)。\(T_s^2=1+\xi T_s\)，\(T_s\) 的系数是 \(\xi\)，次数 \(1=KD-L(w)\)；上界 \((K-1)D=1\)。

## 在本问题中的作用

这是证明的最后一步，给出上界 \(D\le N_L(W)\)；与经典的下界 \(D\ge N_L(W)\)（[[nlw-lower-bound]]）合起来就是[[sharp-bound-theorem|最优界定理]]。它用到 Proposition 5.5 的全部结论：\(y=u\,w_J\) 给出陪集，\(u\,w_J\,u^{-1}\) 约化给出上界。Lean 条目：[sharp-compression](#/lean/item/sharp-compression)，以及 [sharp-longest](#/lean/item/sharp-longest)、[sharp-demazure](#/lean/item/sharp-demazure)。

## 常见误区

- \(P\) 是 \(W_J\) 的 Hecke 代数里的元素，不是 \(\mathcal H\) 里的 \(T_a\) 本身；压缩只描述 \(T_a\) 落回陪集 \(uW_J\) 的那部分作用。
- 满支撑是必要的：若 \(h\) 只用到 \(J\) 的一部分字母，\(T_h\) 的幂到不了 \(T_{w_J}\)，下界就无从谈起。
- \(K=\ell(w_J)+1\) 只是一个足够大的选择，不是最优的。

## 出处

- Tang 2026 §6、Lemma 6.1、Lemma 6.2、Proposition 6.3、Lemma 6.4、Lemma 6.5、Proposition 6.6、Lemma 6.7。
- Lean：`LusztigBound/Sharp/Longest.lean`、`LusztigBound/Sharp/Demazure.lean`、`LusztigBound/Sharp/Compression.lean`。
