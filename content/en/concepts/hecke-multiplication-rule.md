## Statement

In the [[hecke-algebra]] \(\mathcal{H}\), for \(w\in W\) and \(s\in S\), writing \(\xi_s=v^{L(s)}-v^{-L(s)}\), one has

\[
T_wT_s=\begin{cases}T_{ws}, & \ell(ws)>\ell(w),\\ T_{ws}+\xi_s\,T_w, & \ell(ws)<\ell(w).\end{cases}
\]

The symmetric version for left multiplication: \(T_sT_w=T_{sw}\) if \(\ell(sw)>\ell(w)\); \(T_sT_w=T_{sw}+\xi_sT_w\) if \(\ell(sw)<\ell(w)\).

Proof (length-decreasing case): let \(w'=ws\); then \(\ell(w')=\ell(w)-1\) and \(T_w=T_{w'}T_s\), so

\[
T_wT_s=T_{w'}T_s^2=T_{w'}(\xi_sT_s+1)=\xi_sT_w+T_{ws}.
\]

## Intuition

When multiplying on the right by a generator, if the length goes up we just “take a step” as in the group; if the length goes down (\(s\) is a right descent, [[descent-set]]), the computation **branches** into two:

- the **moving branch**: \(T_{ws}\), with unchanged coefficient;
- the **staying branch**: \(\xi_sT_w\); the element does not move, the coefficient is multiplied by \(\xi_s\), and the degree increases by \(L(s)\).

All degrees come from staying branches. Whether a branching occurs is decided by the [[descent-root-criterion]]: \(\ell(ws)<\ell(w)\iff w\alpha_s\in\Phi^-\). The rule contains no minus sign; this is the root of the “no cancellation” arguments later on.

## Examples

- **Rank 1**: \(T_sT_s=T_e+\xi_sT_s\).
- **A₂**: \(T_{st}T_s=T_{sts}\) (length-increasing); \(T_{sts}T_s=T_{st}+\xi T_{sts}\) (length-decreasing, since \(sts\cdot s=st\)).
- **Ã₁**: \(T_{st}T_t=T_s+\xi_tT_{st}\); \(T_{st}T_s=T_{sts}\).

## Role in the problem

This is the atomic operation of all Hecke computations. Applying it repeatedly along a reduced word of \(y\) gives the [[deletion-expansion]] and Chen–Hu's equation (1.2); each choice of the staying branch is one “deletion”, which geometrically corresponds to a wall \(H_n\) crossed by the gallery ([[chamber-path]]). The inductive proof of Appendix B also starts from \(T_xT_{ys}=\sum_z f_zT_zT_s\) and, by this rule, splits each term into the two kinds \(f_zT_{zs}\) and \(f_z\xi_sT_z\) (the latter when \(zs<z\)).

## Common pitfalls

In the length-decreasing case the “staying branch” keeps the original \(T_w\), not \(T_{ws}\); mixing them up leads to wrong \(z_I\) in the deletion expansion.

## Sources

- Lusztig 2003, §3.2 (the rule for left multiplication), the operator \(Q_s\) in the proof of Proposition 3.3 (the rule for right multiplication).
- Chen–Hu, arXiv:2503.06432v10, §1.1 (defining relations), Appendix B (the splitting of \(T_xT_{ys}\)).
- Project reports `definitions-and-theorems.md` Definition 4; `proof-strategy.md` §1.
