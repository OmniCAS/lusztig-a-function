## 内容

- 集合 \(P\) 上的**偏序**（partial order）\(\le\) 满足自反、反对称、传递。只要求自反与传递的关系叫**预序**（preorder）；预序下 \(x\le y\le x\) 定义一个等价关系，预序在等价类上诱导偏序。
- \(x<y\) 指 \(x\le y\) 且 \(x\ne y\)。\(y\) **覆盖** \(x\)（cover）指 \(x<y\) 且不存在 \(z\) 使 \(x<z<y\)；只画覆盖关系的图叫 Hasse 图。
- **区间** \([x,y]=\{z:x\le z\le y\}\)。
- **链**（chain）是两两可比的子集；**反链**（antichain）是两两不可比的子集。
- **分次**（graded）：存在秩函数 \(\rho\)，使 \(y\) 覆盖 \(x\) 时 \(\rho(y)=\rho(x)+1\)。

## 直观理解

偏序允许“有些元素无法比较”。链像一条往上爬的路线；反链像“同一层、互不依赖”的一组元素。

## 例子

\(S_3=A_2\) 上的 Bruhat 序（\(s=(12)\)、\(t=(23)\)）：\(e<s,t<st,ts<sts\)，Hasse 图共 8 条覆盖边，以长度 \(\ell\) 为秩函数分次。\(\{s,t\}\) 与 \(\{st,ts\}\) 是反链，\(e<s<st<sts\) 是一条极大链。

预序的例子：在 \(\mathbb Z\) 上令 \(x\preceq y\) 当且仅当 \(|x|\le|y|\)；\(1\) 与 \(-1\) 互相 \(\preceq\) 但不相等，所以它不是偏序。

## 在本问题中的作用

- [[bruhat-order]] 是以长度为秩的分次偏序，区间有限；KL 多项式以它为指标序。
- [[dominance-order]] 是根系上的偏序。附录 B 证明：同一反演集 \(N(w)\) 内，2-spherical 集恰是 dominance 反链（[[inversion-set-inner-products]]）；[[dominance-antichain-filter]] 由此提出用长反链做筛选。
- [[cells]] 由预序 \(\le_L,\le_R,\le_{LR}\) 定义，胞腔是其等价类。
- 另一个常用偏序是弱序：\(u\le_R w\) 当且仅当 \(\ell(w)=\ell(u)+\ell(u^{-1}w)\)。cone type 与 sandwich 命题用的是这种“长度可加”关系，而不是 Bruhat 序。

## 出处

- Stanley, *Enumerative Combinatorics* Vol. 1, 第 3 章。
- Björner–Brenti 2005 第 2–3 章（Bruhat 序与弱序）。
- Chen–Hu v10 附录 B（dominance 偏序）；Lusztig 2003 第 8 章（胞腔预序）。
