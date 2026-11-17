## 内容

设 \(S\) 是一个集合，\(F(S)\) 是 \(S\) 上的自由群，\(R\subseteq F(S)\) 是一组字（称为关系，relations）。记 \(N(R)\) 为 \(R\) 在 \(F(S)\) 中生成的正规子群（正规闭包）。群的表示（group presentation）是

\[
\langle S\mid R\rangle := F(S)/N(R).
\]

关系常写成等式 \(u=v\)，意思是 \(uv^{-1}\in R\)。

**泛性质（von Dyck 定理）**：若 \(G\) 是群，\(\varphi:S\to G\) 是映射，并且把每个关系中的字母按 \(\varphi\) 代入后在 \(G\) 中都成立，则 \(\varphi\) 唯一地延拓为群同态 \(\langle S\mid R\rangle\to G\)。

## 直观理解

表示只规定“哪些等式被强制成立”，群里的其他一切等式都由它们推出，不多也不少。所以从表示出发构造同态很容易（只需验证关系），但反方向的问题——两个字是否相等（字问题）、某个元素的阶是多少——一般都很难。Coxeter 群的优点是这些问题都可以借助一个具体的线性表示来回答。

## 例子

- \(\langle s\mid s^2\rangle\cong\mathbb Z/2\)。
- \(\langle s,t\mid s^2,\ t^2,\ (st)^3\rangle\cong S_3\)：取 \(s\mapsto(12)\)、\(t\mapsto(23)\)，三个关系都成立，由泛性质得到满同态；另一方面，由 \(s^2=t^2=e\) 与 \((st)^3=e\) 推出 \(sts=tst\)，任意字都能化成 \(e,s,t,st,ts,sts\) 之一，至多 6 个元素，所以这个满同态是同构。
- \(\langle s,t\mid s^2,\ t^2\rangle\) 是无限二面体群：没有关于 \(st\) 的关系，\(st\) 的阶无限。

## 在本问题中的作用

- [[coxeter-system]] 的定义就是表示 \(\langle S\mid (st)^{m_{st}}=e\rangle\)。符号特征 \(\operatorname{sgn}(s)=-1\)、几何表示等同态，都是用泛性质验证关系后得到的（Lusztig 2003 §1.1、Proposition 1.3）。
- 带权 [[hecke-algebra]] 同样用生成元 \(T_s\) 与关系 \((T_s-v^{L(s)})(T_s+v^{-L(s)})=0\) 及辫子关系定义（Lusztig 2003 §3.2）。
- 表示本身不直接告诉你 \(st\) 的阶恰为 \(m_{st}\)（而不是它的真因子）；这需要构造一个具体表示来证明（Lusztig 2003 Proposition 1.3(b)）。

## 出处

- Humphreys 1990 §5.1；Björner–Brenti 2005 §1.1。
- Lusztig 2003 §1.1、Proposition 1.3、§3.2。
- 自由群、正规闭包与 von Dyck 定理：标准代数教材。
