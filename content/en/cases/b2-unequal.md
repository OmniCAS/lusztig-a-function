\(I_2(4)\) with unequal parameters \(L(s)=1,\ L(t)=2\). The two \(\xi\) differ: \(\xi_s=v-v^{-1}\), \(\xi_t=v^2-v^{-2}\); \(N_L(W)=L(w_0)=6\). KL polynomials have negative coefficients: \(p_{t,tst}=-v^{-1}+v^{-3}\).

This is the only finite example with unequal parameters in this group, and several things happen here that are not visible for equal parameters:

- **Structure constants count degree by weight.** \(f_{x,y,z}\) is a polynomial in \(\xi_s,\xi_t\) with nonnegative integer coefficients, and \(\deg_v\) is the largest \(\sum L(s)\) over its monomials, so \(\xi_t\) contributes 2 and \(\xi_s\) contributes 1.
- **KL polynomials are no longer monomials, nor nonnegative.** For example \(c_{tst}=T_{tst}+v^{-2}(T_{st}+T_{ts})+(-v^{-1}+v^{-3})T_t+v^{-4}T_s+(-v^{-3}+v^{-5})\), which can be computed by hand from \(c_tc_sc_t-(v+v^{-1})c_t\).
- **Cells split.** The large cell \(\{s,t,st,ts,sts,tst\}\) of the equal-parameter case splits into three: \(\{s\}\) (\(a=1\)), \(\{t,st,ts,sts\}\) (\(a=2\)), \(\{tst\}\) (\(a=3\)); together with \(\{e\}\) and \(\{w_0\}\) (\(a=6\)) there are 5 two-sided cells.

The Sage cross-check covers only equal parameters, so this example has none; instead the script checks the hand-computed values of \(p_{t,tst}\) and \(p_{e,tst}\) in \(c_{tst}\) above, and as usual verifies the bar invariance and the triangularity of every \(c_w\).
