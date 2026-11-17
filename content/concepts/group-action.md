## 内容

群 \(G\) 在集合 \(X\) 上的（左）作用（group action）是映射 \(G\times X\to X,\ (g,x)\mapsto gx\)，满足 \(ex=x\)、\(g(hx)=(gh)x\)。

- **轨道**（orbit）\(Gx=\{gx:g\in G\}\)；\(X\) 是轨道的不交并。
- **稳定子**（stabilizer）\(\operatorname{Stab}_G(x)=\{g\in G:gx=x\}\) 是子群。
- **轨道–稳定子关系**：\(g\operatorname{Stab}_G(x)\mapsto gx\) 是 \(G/\operatorname{Stab}_G(x)\to Gx\) 的双射；\(G\) 有限时 \(|Gx|=|G|/|\operatorname{Stab}_G(x)|\)。
- **共轭公式**：\(\operatorname{Stab}_G(gx)=g\operatorname{Stab}_G(x)g^{-1}\)。
- 作用**单可迁**（simply transitive）指只有一个轨道且稳定子平凡；此时取定 \(x_0\)，\(g\mapsto gx_0\) 是 \(G\to X\) 的双射。
- **基本区域**（fundamental domain）：子集 \(D\)，使每条轨道与 \(D\) 恰交于一点。

当 \(X=V\) 是向量空间且每个 \(g\) 线性作用时，就是线性表示；对偶空间上的逆步（contragredient）作用由 \(\langle gf,gv\rangle=\langle f,v\rangle\) 确定。

## 直观理解

轨道把“对称意义下相同”的点归为一类；稳定子衡量一个点“有多对称”。越对称的点轨道越小。

## 例子

\(S_3\) 作用在正三角形上：一般位置的点稳定子平凡，轨道有 6 个点；边的中垂线上的一般点被一个反射固定，轨道 3 个点；中心被整个群固定。三条对称轴把平面分成 6 个区域，\(S_3\) 在这 6 个区域上单可迁——这就是 \(A_2\) 的 6 个 chamber。

## 在本问题中的作用

- [[chambers-tits-cone]]：\(W\) 经逆步作用作用在 \(V^*\) 上，在 chambers \(\{wC\}\) 上单可迁；\(\overline C\) 是 Tits 锥 \(U\) 的基本区域。对面 \(C_I\) 中的点 \(f\)，\(\operatorname{Stab}_W(f)=W_I\)；\(wC_I\) 中点的稳定子是 \(wW_Iw^{-1}\)，正是上面的共轭公式（Chen–Hu v10 §2.1）。
- [[finite-stabilizer]]：Lemma 2.3 说 \(f\in U\) 的稳定子有限当且仅当 \(f\in U^\circ\)。
- \(W\) 也作用在正根超平面集 \(\mathfrak P\) 上：\(wH_\alpha=H_{w\alpha}\)；Remark 2.9(2) 用它说明相交集在 \(W\) 作用下仍是相交集。
- [[burnside-lemma]]：\(S_4\) 通过重新编号生成元作用在秩 4 Coxeter 矩阵上，同构类就是轨道。

## 出处

- 标准代数教材（群作用、轨道–稳定子定理）。
- Chen–Hu v10 §2.1（chamber、面 \(C_I\) 的稳定子）、Lemma 2.3、Remark 2.9。
