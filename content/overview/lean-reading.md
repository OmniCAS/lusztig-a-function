这一页写给不读 Lean 的数学家：本站的结论在 Lean 里是怎样陈述的，怎样把一条陈述读成通常的数学语言，以及其中哪些部分需要人来读和信任。例子是主命题，也就是 Lusztig 2003 Conjecture 13.4（Chen–Hu 论文里的 Conjecture 1.1）。它在 Lean 里的写法出自 `lean/Challenge/Sharp.lean`，下面只调整了换行。

## 主命题

```lean
theorem LusztigBound.sharp_bound
    {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} [Finite B]
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    {x y z : W} {n : ℤ}
    (h : (hb.structConst x y z).coeff n ≠ 0) :
    n ≤ (LusztigBound.nL cs L : ℤ)
```

**用数学语言读。** 设 \((W,S)\) 是有限秩 Coxeter 系统，\(L\) 是正权函数，\(H\) 是 \((W,S,L)\) 的 Hecke 代数，\(T_w\) 是标准基，\(T_xT_y=\sum_zf_{x,y,z}T_z\)。如果 \(v^n\) 在 \(f_{x,y,z}\) 中的系数非零，那么 \(n\le N_L(W)\)。也就是

\[
v^{-N_L(W)}f_{x,y,z}\in\mathbb Z[v^{-1}]\qquad\text{对所有 }x,y,z\in W .
\]

## 逐项对照

- `{B : Type u}`：一个集合 \(B\)，用来给单反射编号，\(S=\{s_i\mid i\in B\}\)。`Type u` 里的 `u` 是“宇宙层级”，只管集合大小的记账，读的时候可以忽略。
- `{W : Type v} [Group W]`：一个群 \(W\)。
- `{M : CoxeterMatrix B}`：Coxeter 矩阵 \(M=(m_{ij})_{i,j\in B}\)（Mathlib 用 \(m_{ij}=0\) 表示 \(\infty\)）。
- `[Finite B]`：\(B\) 是有限集，即有限秩。
- `(cs : CoxeterSystem M W)`：\(W\) 是以 \(M\) 为 Coxeter 矩阵的 Coxeter 群，即给定了同构 \(W\cong\langle s_i\mid(s_is_j)^{m_{ij}}=1\rangle\)。`cs.simple i` 是 \(s_i\)，`cs.length w` 是 \(\ell(w)\)。
- `(L : WeightFunction cs)`：正权函数 \(L:W\to\mathbb N\)：当 \(\ell(ww')=\ell(w)+\ell(w')\) 时 \(L(ww')=L(w)+L(w')\)，并且 \(L(s)>0\)。
- `(H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]`：一个环 \(H\)，同时是 \(\mathcal A=\mathbb Z[v,v^{-1}]\) 上的代数。`ℤ[T;T⁻¹]` 是 Mathlib 里 Laurent 多项式环的记号，**其中的 `T` 就是论文里的 \(v\)，和 \(T_w\) 无关**。
- `(hb : HeckeBasis cs L H)`：\(H\) 是 \((W,S,L)\) 的 Hecke 代数，即给定一组以 \(W\) 为指标的 \(\mathcal A\)-基 \((T_w)\)，满足 \(T_wT_{w'}=T_{ww'}\)（当 \(\ell(ww')=\ell(w)+\ell(w')\)）和 \(T_s^2=(v^{L(s)}-v^{-L(s)})T_s+T_e\)。
- `hb.structConst x y z`：结构常数 \(f_{x,y,z}\in\mathcal A\)，即 \(T_xT_y\) 按基 \((T_z)\) 展开的系数。
- `(…).coeff n`：Laurent 多项式里 \(v^n\) 的系数。
- `(h : … ≠ 0)`：一条假设，名字叫 `h`：\(v^n\) 在 \(f_{x,y,z}\) 中的系数非零。
- `LusztigBound.nL cs L`：\(N_L(W)=\max\{L(w_I)\mid I\subseteq S,\ W_I\ \text{有限}\}\)，\(w_I\) 是 \(W_I\) 的最长元。
- 最后一个冒号后面的 `n ≤ (… : ℤ)`：结论 \(n\le N_L(W)\)；`(… : ℤ)` 只是把自然数看成整数。

## 几条通用的读法

1. 格式是 `theorem 名字 (对象和假设) : 结论`。最后一个冒号之前都是“设……”，之后是“则……”。
2. `x : W` 读作 \(x\in W\)；`h : P`（`P` 是命题）读作“假设 P 成立”，`h` 是这条假设的名字。
3. 三种括号在数学上没有区别：圆括号是明确给出的对象或假设，花括号是能从上下文推出的对象，方括号是“结构”类的假设，例如 `[Group W]` 表示 \(W\) 带有群结构。
4. `hb.structConst` 这样的点记号表示“由 `hb` 确定的 `structConst`”；前缀 `LusztigBound.` 只是命名空间。

## 数学家通常会问的两点

- **为什么写“任意满足条件的 \(H\)”，而不是“那个 Hecke 代数”。** 两条乘法规则已经决定了全部结构常数，所以陈述对每一个这样的 \(H\) 都成立；另有一条定理 `exists_hecke_algebra` 证明这样的 \(H\) 确实存在，所以结论不是空的。
- **\(N_L(W)\) 怎样定义。** 在 Lean 里它定义为集合 \(\{L(w_I)\}\) 的上确界（`sSup`）；另有一条定理 `nL_isGreatest` 证明有限秩时它确实是最大值。

## 配套的两条陈述

- `theorem_1_3`（Chen–Hu 的主定理，`lean/Challenge/Main.lean`）：结论是 `∃ N : ℕ, ∀ H …, hb.IsBound N`，即存在 \(N\)，对每个 Hecke 代数 \(H\) 都是界。`hb.IsBound N` 展开就是“\(v^n\) 在某个 \(f_{x,y,z}\) 中系数非零 \(\Rightarrow\) \(n\le N\)”。
- `sharp_bound_isLeast`（`lean/Challenge/Sharp.lean`）：结论是 `IsLeast {N : ℕ | hb.IsBound N} (nL cs L)`，即 \(N_L(W)\) 是所有界中最小的，也就是 \(\max_{x,y,z}\deg f_{x,y,z}=N_L(W)\)。

## 需要人来读和信任的部分

陈述文件（`lean/Challenge/` 目录）里，证明的位置写的是 `sorry`，表示“此处不给证明”；完整证明在 `lean/Solution/` 里同名的文件中。comparator 核对三件事：两边的陈述完全相同；证明通过 Lean 内核的检查；只用到三条标准公理（`propext`、`Quot.sound`、`Classical.choice`，即通常的经典数学）。所以需要人来读的只有陈述和它用到的定义：`Defs/Hecke.lean`（76 行）、`Defs/Conjecture.lean`（55 行），Kazhdan–Lusztig 基的部分再加 `Defs/KL.lean`（51 行）。这些可信定义都在 `lean/LusztigBound/Defs/` 里，所以要读的就是 `lean/Challenge/`（陈述）和 `lean/LusztigBound/Defs/`（定义）两个目录；这两个目录里的文件不引用本仓库的其他文件（除了 `LusztigBound/Defs/` 本身），清单的导出脚本会检查这一点。证明本身不需要人来读。

单个概念在 Lean 里怎样定义，见概念页末尾的“Lean 里怎么表达”一节，例如 [Hecke 代数](#/c/hecke-algebra)。全部认证的陈述按论文条目列在[形式化总览](#/lean)；主命题的条目页是 [Conjecture 1.1 的认证命题](#/lean/item/sharp-bound)，证明怎样展开见[最优界的证明](#/sharp-guide)。
