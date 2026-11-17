## 定义

Tang 的**延拓锥** \(C(w)=\{c\in W\mid\ell(wc)=\ell(w)+\ell(c)\}\) 就是 [[cone-types|cone type]] \(\mathcal T(w)\)：可以接在 \(w\) 右边而不缩短的元素。记号与本站的 [[inversion-set]] 页相同：\(N(w)=\{\beta\in\Phi^+\mid w\beta<0\}\)，并记 \(\mathrm{Inv}(c)=N(c^{-1})\)。长度公式

\[
\ell(wc)+2\,|N(w)\cap\mathrm{Inv}(c)|=\ell(w)+\ell(c)
\]

说明 \(c\in C(w)\) 当且仅当 \(N(w)\cap\mathrm{Inv}(c)=\varnothing\)。

设 \(C\) 是一个延拓锥。它的**边界** \(\partial C\) 是这样的正根 \(\gamma=d\alpha_s\)：\(d\in C\)，而相邻的 \(ds\notin C\)。（\(C\) 对前缀封闭，所以这时必有 \(ds>d\)，\(\gamma\) 自动是正根。）

**Tang 2026 Lemma 3.1.** 设 \(C\) 是延拓锥，\(\gamma\in\partial C\)。

1. 有一个**见证** \(c_\gamma\)，使得对每个 \(C(w)=C\) 的 \(w\) 都有 \(N(w)\cap\mathrm{Inv}(c_\gamma)=\{\gamma\}\)。特别地 \(\partial C\subseteq N(w)\)。
2. 对每个 \(C(w)=C\) 的 \(w\)，\(\ell(wr_\gamma)=\ell(w)-1\)。
3. \(C=\{c\mid c^{-1}\gamma>0\ \text{对所有}\ \gamma\in\partial C\}\)。

## 直观理解

把 \(W\) 的元素看成 [[chambers-tits-cone|chamber]]，把 \(C\) 看成一片 chamber。正根 \(\gamma\) 对应一面墙 \(H_\gamma\)。\(\gamma=d\alpha_s\in\partial C\) 的意思是：\(C\) 里的 chamber \(d\) 与 \(C\) 外的 chamber \(ds\) 隔着墙 \(H_\gamma\) 相邻，所以这面墙是 \(C\) 的一面“围墙”。第 3 条说 \(C\) 恰好是这些围墙围出的区域：**要证 \(c\in C\)，只需检查 \(c^{-1}\gamma>0\) 对每个边界根 \(\gamma\) 成立**，也就是没有一面围墙隔开 chamber \(c\) 与 \(e\)。第 1 条说每面围墙都可以单独越过：见证 \(c_\gamma\) 在所有围墙中只越过 \(\gamma\) 这一面。

## 例子

**\(A_2\)**，\(S=\{s,t\}\)，单根 \(\alpha_s,\alpha_t\)，第三个正根 \(\alpha_s+\alpha_t\)。

| \(w\) | \(C(w)\) | \(\partial C(w)\) | \(N(w)\) |
|---|---|---|---|
| \(e\) | \(W\) | 空 | 空 |
| \(s\) | \(\{e,t,ts\}\) | \(\{\alpha_s\}\) | \(\{\alpha_s\}\) |
| \(st\) | \(\{e,s\}\) | \(\{\alpha_t,\ \alpha_s+\alpha_t\}\) | \(\{\alpha_t,\ \alpha_s+\alpha_t\}\) |
| \(sts\) | \(\{e\}\) | \(\{\alpha_s,\alpha_t\}\) | 全部三个正根 |

以 \(C(st)=\{e,s\}\) 为例：chamber \(e\) 贴着墙 \(\alpha_t\)（因为 \(t\notin C\)），chamber \(s\) 贴着墙 \(s\alpha_t=\alpha_s+\alpha_t\)（因为 \(st\notin C\)）。见证可取 \(c_{\alpha_t}=t\) 与 \(c_{\alpha_s+\alpha_t}=st\)：\(\mathrm{Inv}(t)=\{\alpha_t\}\)，\(\mathrm{Inv}(st)=N(ts)=\{\alpha_s,\ \alpha_s+\alpha_t\}\)，与 \(N(st)\) 的交各只有一个根。第 3 条：\(c=s\) 满足 \(s\alpha_t=\alpha_s+\alpha_t>0\)、\(s(\alpha_s+\alpha_t)=\alpha_t>0\)，所以 \(s\in C\)；\(c=t\) 有 \(t^{-1}\alpha_t=-\alpha_t<0\)，所以 \(t\notin C\)。

```widget cone
group: A2
w: st
fallback: figures/a2-cone-boundaries.svg
alt: A₂ 的锥 C(s) 与 C(st) 及其边界
caption: 图：\(A_2\) 的六个 chamber 与三面墙，\(w=st\) 画成房间 \(w^{-1}C=tsC\)。阴影是锥 \(C(st)=\{e,s\}\)；边界是墙 \(\alpha_t\)（单根，蓝）与墙 \(\alpha_s+\alpha_t\)（非单根，橙），粗线是贴着它们的面板：墙 \(\alpha_s+\alpha_t\) 只贴着 chamber \(s\)，不贴着 \(e\)。点一个房间换 \(w\)，上表的四个锥都能这样看到；\(\widetilde A_2\) 的锥是无限的。
```

注意 \(C(st)\) 的边界里有非单根 \(\alpha_s+\alpha_t\)：一般的锥，边界根不必是单根。最优界证明的核心恰恰是说，对那个最短的 \(y\)，边界根全是单根（[[boundary-simple-roots]]）。

**\(\widetilde A_1\)**：以 \(s\) 结尾的 \(w\) 有 \(C(w)=\{e,t,ts,tst,\dots\}\)（不以 \(s\) 开头的元素），边界只有 \(\{\alpha_s\}\)。

## 在本问题中的作用

Lemma 3.1 的三条在最优界证明里各有用处：

- 第 1 条给出 \(\partial C\subseteq N(w)\)，是[[boundary-simple-roots|短论证]]第 1 步“\(W_I\) 有限”的依据，也是 [[boundary-fold-roots|Lemma 4.3]] 的工具；
- 第 2 条在 [[boundary-fold-roots|Lemma 4.4]] 中给出更短的 \(yr_\gamma\)，与 \(y\) 最短矛盾；
- 第 3 条在短论证第 3 步和 [[tang-prop-5-5|Proposition 5.5]] 中用来判断一个元素是否在锥里。

Lean 条目：[sharp-cone](#/lean/item/sharp-cone)。

## 常见误区

- 边界根不是反演集：\(\partial C\subseteq N(w)\)，一般更小。例如 \(C(sts)=\{e\}\) 的边界只有两个单根，而 \(N(sts)\) 有三个正根。
- 边界由锥 \(C\) 决定，不依赖代表 \(w\) 的选取；同一个锥可以有很多代表。

## 出处

- Tang 2026 §3、Lemma 3.1。
- cone type 的一般理论：Parkinson–Yau 2022 §1.7、Proposition 1.14。
- Lean：`LusztigBound/Sharp/Cone.lean`。
