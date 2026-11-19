## Statement

Lusztig 2003 §14.1–14.2, **assuming that \((W,S,L)\) is bounded** (it is not required that \(N_L(W)\) be a bound). Notation: for \(a\) and \(\gamma_{x,y,z}\) see [[a-function]]; for \(\le_L,\le_R,\le_{LR}\) see [[cells]]; for \(z\in W\), define \(\Delta(z)\ge 0\) by \(p_{1,z}=n_zv^{-\Delta(z)}+(\text{lower-order terms})\) (\(n_z\in\mathbb Z\setminus\{0\}\)), and set \(\mathcal D=\{z\in W:\ a(z)=\Delta(z)\}\). The conjectures:

- **P1** For all \(z\), \(a(z)\le\Delta(z)\).
- **P2** If \(d\in\mathcal D\) and \(\gamma_{x,y,d}\ne 0\), then \(x=y^{-1}\).
- **P3** For each \(y\) there is a unique \(d\in\mathcal D\) with \(\gamma_{y^{-1},y,d}\ne 0\).
- **P4** If \(z'\le_{LR}z\), then \(a(z')\ge a(z)\); hence \(a\) is constant on two-sided cells.
- **P5** If \(d\in\mathcal D\) and \(\gamma_{y^{-1},y,d}\ne 0\), then \(\gamma_{y^{-1},y,d}=n_d=\pm 1\).
- **P6** If \(d\in\mathcal D\), then \(d^2=1\).
- **P7** \(\gamma_{x,y,z}=\gamma_{y,z,x}\).
- **P8** If \(\gamma_{x,y,z}\ne 0\), then \(x\sim_L y^{-1}\), \(y\sim_L z^{-1}\), \(z\sim_L x^{-1}\).
- **P9** If \(z'\le_L z\) and \(a(z')=a(z)\), then \(z'\sim_L z\).
- **P10** If \(z'\le_R z\) and \(a(z')=a(z)\), then \(z'\sim_R z\).
- **P11** If \(z'\le_{LR}z\) and \(a(z')=a(z)\), then \(z'\sim_{LR}z\).
- **P12** For \(I\subseteq S\) and \(y\in W_I\), \(a(y)\) computed in \(W_I\) equals \(a(y)\) computed in \(W\).
- **P13** Every left cell contains exactly one \(d\in\mathcal D\), and \(\gamma_{x^{-1},x,d}\ne 0\) for all \(x\) in that cell.
- **P14** For all \(z\), \(z\sim_{LR}z^{-1}\).
- **P15** Let \(v'\) be another indeterminate, and let \(h'_{x,y,z}\) be obtained from \(h_{x,y,z}\) by replacing \(v\) by \(v'\). If \(a(w)=a(y)\), then \(\sum_{y'}h'_{w,x',y'}h_{x,y',y}=\sum_{y'}h_{x,w,y'}h'_{y',x',y}\).

§14.3–14.14 prove: if P1–P3 and an auxiliary statement \(\tilde{\mathrm P}\) hold, then P4–P14 hold automatically.

## Intuition

P1–P15 extend the cell structure known for finite Weyl groups to general \((W,S,L)\): \(a\) is constant on cells and monotone (P4, P9–P11), each left cell has a unique “distinguished involution” \(d\) (P2, P3, P5, P6, P13), and the leading coefficients \(\gamma\) have a cyclic symmetry (P7, P8). These are exactly the properties needed to construct the [[asymptotic-ring-j|asymptotic ring J]].

## Examples

Rank 1, \(L(s)=a\): \(p_{1,s}=v^{-a}\), so \(\Delta(s)=a=a(s)\) and \(n_s=1\); moreover \(\Delta(1)=a(1)=0\), so \(\mathcal D=\{1,s\}\). The only nonzero leading coefficients are \(\gamma_{1,1,1}=\gamma_{s,s,s}=1\), and P1–P15 can be checked directly one by one. For example P13: the two left cells \(\{1\},\{s\}\) each contain one \(d\).

## Role in the problem

**In Lean (November 2026).** P1–P15 are written as Lean propositions, without proofs. What comparator certifies is: that the data they depend on (the Kazhdan–Lusztig basis, \(h_{x,y,z}\), \(a\)) exists and is unique; the 13 basic facts of the book that the reduction uses; and all the deductions of Lusztig 2003 14.4–14.14, the implications that derive P4–P14 from \(\tilde P\), P1, P2 and P3. The premises \(\tilde P\), P1, P2, P3 themselves are not proved. The statements were tested numerically on a number of small groups; in the course of this it turned out that Lusztig's auxiliary statement \(\tilde P\) can fail for unequal parameters (a computation of this project, checked by hand; the counterexample in \(B_2\) is certified in Lean; \(\tilde P\) is not one of the conjectures). What each of the fifteen says, how they imply one another, and two complete examples are in the guide [What P1–P15 say](#/p1-p15-guide).

Following the text of Chen–Hu v10 §1.1:

- P1–P15 presuppose boundedness, and do not require \(N_L(W)\) to be a bound.
- For equal parameters \(L=\ell\) they have been verified **under the boundedness assumption** (Lusztig 2003 §15 and Lusztig 1987); the proof uses KL positivity, proved by Elias–Williamson: \(h_{x,y,z}\in\mathbb N[v,v^{-1}]\), \(p_{y,w}\in\mathbb N[v^{-1}]\) (§15.1). §15.1 also notes that P1–P6 do not need the boundedness assumption.
- More generally, in the quasisplit case (§16), P1–P15 have also been verified under the boundedness assumption.
- In some other cases where boundedness has been proved in the sense of Conjecture 13.4, P1–P15 have also been proved, e.g. Gao–Xie 2021 (hyperbolic rank 3), Geck 2011, Guilhot–Parkinson 2019 (affine \(G_2\), arbitrary parameters), Shi–Yang 2015 (weighted universal), Xie 2021 (complete graphs).

Relation to [[chen-hu-main-theorem|Theorem 1.3]]: the introduction of the paper only lists the conditional results above, and does not state the combined conclusion as a separate theorem. What follows directly by logic is: for finite rank and equal parameters boundedness now holds unconditionally, so the assumption of §15 is satisfied, and P1–P15 hold for all Coxeter groups of finite rank with equal parameters; the same goes for the quasisplit case (§16.2 assumes \(\tilde S\) finite). In the general case of unequal parameters positivity is lacking; Theorem 1.3 only removes the premise “bounded”, and P1–P15 themselves remain conjectures.

## Common pitfalls

- The premise of P1–P15 is “bounded”, not “\(N_L(W)\) is a bound”; so they do not depend on Conjecture 13.4.
- “Verified for equal parameters” has two conditions: boundedness (now provided by Chen–Hu) and KL positivity (Elias–Williamson). For unequal parameters positivity fails in general: in Lusztig 2003 §13.11 (\(I_2(m)\), \(m\) even, \(L_2>L_1\)) the leading coefficient of \(h_{2_{m-1},2_{m-1},2_{m-1}}\) is \((-1)^{(m-2)/2}\), which is \(-1\) for \(m=4\).

## Sources

- Lusztig 2003 (arXiv v2) §14.1–14.4, Conjectures 14.2, §15.1–15.7, §16 (in particular 16.2, 16.11).
- Lusztig 1987 *Cells in affine Weyl groups II* (as cited by Chen–Hu).
- Elias–Williamson 2014 (KL positivity).
- Chen–Hu v10 §1.1, items (1)(2) of “boundedness property … instances”.
- Project report `conjectures-and-next-questions.md` §5.
