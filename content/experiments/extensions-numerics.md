## 问题

最优界证明之后，[问题的延伸](#/extensions-guide)一页提出了几条推广和猜想。它们的证明思路没有形式化，猜想也没有证明，所以先问：在可以直接计算的群上，它们是否成立？

1. 局部最优界：\(\deg f_{x,y,z}\le N_L(W_{\mathrm{supp}(x)\cap\mathrm{supp}(y)})\)，以及由迹的对称性得到的两个变体（检验 1）。
2. 极值三元组的形状（猜想 D1）：\(\deg f_{x,y,z}=N_L(W)\) 时，\(z\) 是否总形如 \(x\cdot w_I\cdot y\)，\(L(w_I)=N_L(W)\)，长度相加（检验 2）。
3. 首项系数：\(\deg f_{x,y,z}=N_L(W)\) 时，\(v^{N_L(W)}\) 的系数是否总是 1（检验 3）。
4. 局部的 \(a\)-函数界（猜想 D3）：\(a(z)\le N_L(W_{\mathrm{supp}(z)})\)（检验 4，只在有限群上）。
5. \(\tilde P_=\)：Lusztig 的辅助命题 \(\tilde P\) 只保留 \(a(z')=a(z)\) 的情形（检验 5，只在有限群上）。

## 方法

- **有限群**（`candidates.py`）：用 [P1–P15 的数值检验](#/exp/p1-p15-small-groups)的 Hecke 代数代码（`lean/scripts/check_p1_p15_small_groups.py`），在整系数 Laurent 多项式上直接计算 \(f_{x,y,z}\)、Kazhdan–Lusztig 基、\(h_{x,y,z}\) 与 \(a\)-函数，对全部 \(x,y,z\) 做检验 1 到 5。
- **无限群**（`infinite_f.py`、`rank4.py`）：\(m_{st}\in\{2,3,4,6,\infty\}\) 的 Coxeter 群实现为广义 Cartan 矩阵的 Weyl 群，元素是作用在根格上的整数矩阵；\(s\) 是 \(w\) 的右下降当且仅当 \(w\alpha_s\) 是负根。对长度不超过给定值的全部 \(x,y\) 计算 \(T_xT_y\)，做检验 1 到 3。
- **秩 4 的抽样**（`rank4_sample.py`）：在小球里随机抽取 \(x,y\)；另一组只从 \(\Lambda\) 里抽，这样能得到足够多的次数为 \(N\) 的三元组。随机数发生器的初始状态固定，重跑得到同样的样本。
- **两个具体例子**：`peq_detail.py` 列出 \(B_3\) 上 \(\tilde P_=\) 的全部反例；`coeff2.py` 列出 \(\tilde A_2\) 里首项系数为 2 的最短的几个三元组。

## 规模与参数

| 脚本 | 群与权 | 范围 |
|---|---|---|
| `candidates.py` | \(A_1\times A_1\)，\(A_2\)，\(A_3\)，\(B_2\) 四组权，\(G_2\) 三组权，\(I_2(8)\)，\(B_3\) 五组权，共 16 种 | 全部元素 |
| `infinite_f.py` | 仿射 \(\tilde A_2\)，\(\tilde C_2\) 三组权，\(\tilde G_2\) 两组权；双曲 \((3,3,4)\)、\((4,4,4)\)；\((2,4,\infty)\)，universal，\((3,\infty,\infty)\)；共 11 种，都是秩 3 | 长度不超过 6 到 8 的全部 \(x,y\) |
| `rank4.py` | Chen–Hu 的 Example 5.3 的群（三组权）；4-圈（标号 4、3、3、3）；另一个秩 4 的群；共 5 种 | 长度不超过 6 的全部 \(x,y\) |
| `rank4_sample.py` | Example 5.3 的群（三组权）与 4-圈 | 在小球里抽 4000 到 6000 对；从 \(\Lambda\) 里抽每种 2 万对（元素池 16 到 109 个，长度不超过 10 或 11） |

\(B_3\) 的生成元记作 \(t,s,u\)，\(t\) 是双键上的那个，权按 \((L(t),L(s),L(u))\) 写。每个脚本在笔记本电脑上不到半分钟。

## 结果

- **检验 1（局部最优界）**：32 种情形都没有违反。
- **检验 2（极值三元组）**：都没有反例。秩 3 的 11 种情形里，次数为 \(N\) 的三元组有 14 到 7359 个；秩 4 从 \(\Lambda\) 抽样的四种情形各得到 1505 到 3854 个（有重复）。
- **检验 3（首项系数）**：有限群里总是 1。仿射 \(\tilde A_2\)（\(L=\ell\)，\(N=3\)）的 1419 个次数为 3 的三元组里有 15 个系数是 2；最短的一个是 \(x=y=z=s_0s_1s_0s_2s_0s_1s_0\)，\(f_{x,x,x}=2v^3-5v+5v^{-1}-2v^{-3}=2\xi^3+\xi\)。用 \(x\) 的四个不同的约化表达式重算，结果相同；这个等式后来在 Lean 里认证（[形式化条目](#/lean/item/ext-affine-a2)）。
- **检验 4（局部 \(a\)-函数界）**：16 种有限群的情形都成立。
- **检验 5（\(\tilde P_=\)）**：\(B_3\)、\(L=(2,1,1)\) 有 8 个反例，其余 15 种情形成立。例如 \((x,y,z,z')=(stsus,\ sust,\ stu,\ tstu)\)：\(a=3\)，\(\gamma_{x,y,z^{-1}}=1\)，\(z'\leftarrow_Lz\)，\(z\sim_Lz'\)，而对所有 \(x'\) 都有 \(h_{x',y,z'}=0\)。同一批群上，不加限制的 \(\tilde P\) 在除交换群 \(A_1\times A_1\) 以外的每种不等参数情形都有反例。

## 结论与局限

- 这些是数值证据，不是证明。局部最优界有证明思路（[问题的延伸](#/extensions-guide) A1），没有形式化。
- 秩 3 的情形都在已知的范围内（Gao 的定理覆盖秩 3）；秩 4 只检验了两个群，并且是小球里的抽样，不是穷举。
- 首项系数为 2 的例子否定了“首项系数总是 0 或 1”；这个系数数的是什么还不清楚。
- \(\tilde P_=\) 的 8 个反例是计算结果，2026-11-19 由第二个独立编写的程序复现（结果完全一致）；其中 \((stsus,\ sust,\ stu,\ tstu)\) 这一个已在 Lean 里认证（内核计算，[形式化条目](#/lean/item/conj-p-tilde-eq-b3)）。反例恰有 8 个这一点没有手算复核，也没有在 Lean 里认证。它们不与 Lusztig 的归约矛盾：归约是蕴含关系，\(\tilde P\) 是在等参数时成立的辅助命题。

## 复现

```bash
cd scripts/experiments/extensions
python3 -B candidates.py
python3 -B infinite_f.py
python3 -B rank4.py
python3 -B rank4_sample.py
python3 -B peq_detail.py
python3 -B coeff2.py
```

输出存在同一目录的 `output/` 下，每个脚本一个文件。

## 出处

- 脚本：本站仓库 `scripts/experiments/extensions/`（`candidates.py`、`infinite_f.py`、`rank4.py`、`rank4_sample.py`、`peq_detail.py`、`coeff2.py`）；有限群的部分用到 `lean/scripts/check_p1_p15_small_groups.py`。
- 推广与猜想的陈述：[问题的延伸](#/extensions-guide)，以及项目报告 `11-17-extensions.md`。
