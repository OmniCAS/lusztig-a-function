## 内容

对 \(m\ge2\)，二面体群（dihedral group）\(D_m\) 是平面正 \(m\) 边形的对称群，阶为 \(2m\)：\(m\) 个旋转（含恒等）与 \(m\) 个反射。取两条夹角为 \(\pi/m\) 的对称轴对应的反射 \(s,t\)，则 \(st\) 是转角 \(2\pi/m\) 的旋转，阶为 \(m\)，并且

\[
D_m\cong\langle s,t\mid s^2=t^2=(st)^m=e\rangle .
\]

无限二面体群（infinite dihedral group）是 \(D_\infty=\langle s,t\mid s^2=t^2=e\rangle\)。它可以实现为实直线上的两个反射 \(s(x)=-x\)、\(t(x)=1-x\)，此时 \(ts(x)=x+1\) 是平移，阶无限。

两种情形下每个元素都是交错字：记 \(1_k=sts\cdots\)、\(2_k=tst\cdots\)（各 \(k\) 个字母）。\(m<\infty\) 时元素为 \(1_k,2_k\ (0\le k\le m)\)，仅有 \(1_0=2_0\)、\(1_m=2_m\) 两处重合；\(m=\infty\) 时仅 \(1_0=2_0\)。

记号提醒：有的教材把阶为 \(2m\) 的二面体群记为 \(D_{2m}\)。在 Coxeter 群语言中它记作 \(I_2(m)\)，见 [[dihedral-coxeter-i2m]]。

## 直观理解

两面镜子夹角为 \(\theta\) 时，先后做两次反射等于转角 \(2\theta\) 的旋转。\(\theta=\pi/m\) 时转 \(m\) 次回到原位；两面镜子平行（夹角为 0）时，两次反射是平移，永远回不来。

## 例子

- \(m=3\)：\(D_3\cong S_3\)，\(s=(12)\)、\(t=(23)\)，\(st=(123)\) 阶为 3。
- \(m=2\)：两条轴垂直，\(s,t\) 交换，\(D_2\cong\mathbb Z/2\times\mathbb Z/2\)。

## 在本问题中的作用

- 秩 2 的 Coxeter 群就是二面体群；任意两个生成元 \(s\ne t\) 生成的 [[parabolic-subgroup]] 是 \(D_{m_{st}}\)，辫子关系 \(sts\cdots=tst\cdots\) 就是等式 \(1_{m}=2_{m}\)。
- [[dihedral-criterion]]（Chen–Hu Lemma 2.5）：两个反射 \(\sigma_P,\sigma_Q\) 总生成一个二面体群，它有限当且仅当 \(|\operatorname{B}(\alpha_P,\alpha_Q)|<1\)，当且仅当 \(P\cap Q\cap U^\circ\ne\varnothing\)。“两个超平面相交”的含义最终就是“生成有限二面体群”。
- Lusztig 2003 §13.4 对无限二面体群直接写出 \(T_xT_y\) 的展开，验证了猜想。

## 出处

- Humphreys 1990 §1.1。
- Lusztig 2003 Corollary 1.4、第 7 章、§13.4。
- Chen–Hu v10 Lemma 2.5。
