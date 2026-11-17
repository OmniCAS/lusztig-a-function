## Content

We use the notation of [[tang-prop-5-5|Proposition 5.5]]: \(D\) is the maximal degree, \(f_{a,y,y}\) attains \(D\), \(y\) is shortest, \(y=u\,w\), \(w=w_J\). For \(h\in W_J\) let

\[
p_h=f_{a,u,uh},\qquad P=\sum_{h\in W_J}p_h\,T_h,
\]

which is an element of the Hecke algebra of \(W_J\). Tang 2026 §6 obtains \(D\le L(w_J)\) in five steps:

1. **Compression** (Proposition 6.3): the action of \(T_a\) on the coset \(uW_J\) is left multiplication by \(P\) in the Hecke algebra of \(W_J\), looking only at the part that lands back in the coset: \(f_{a,uk,uh}=\sum_{h'}p_{h'}f_{h',k,h}\) (\(k,h\in W_J\)).
2. **Degree estimate** (part of Proposition 6.3, based on the estimate of Lemma 6.2 for the coefficients of \(T_uT_hT_{u^{-1}}\)): \(\deg p_h\le D-L(h)\). It comes from the expansion of \(T_yT_{y^{-1}}=T_uT_w^2T_{u^{-1}}\), together with \(\deg f_{w,w,h}=L(h)\) (Lemma 6.1).
3. **Full support** (Lemma 6.4): there is an \(h\) with \(\deg p_h=D-L(h)\), and the reduced words of any such \(h\) use every letter of \(J\). Otherwise \(h\in W_{I'}\) with \(I'\subsetneq J\), and then \(f_{a,u\,w_{I'},u\,w_{I'}}\) also has degree \(D\), while \(u\,w_{I'}\) is shorter than \(y\). This is the second place in the proof where the minimality of \(y\) is used.
4. **Powers** (Lemma 6.5): take \(K=\ell(w)+1\). For \(h\) of full support, the coefficient of \(T_w\) in \(T_h^K\) is monic of degree \(K\,L(h)-L(w)\): when multiplying by \(h\) repeatedly, “move if the length goes up, stay if it goes down”, and within \(K\) steps one must reach the longest element. By [[degree-no-cancellation|no cancellation of leading terms]], the coefficient of \(T_w\) in \(P^K\) has degree at least
   \(K\bigl(D-L(h)\bigr)+K\,L(h)-L(w)=KD-L(w)\).
5. **Upper bound** (Proposition 6.6, Lemma 6.7): the coefficient of \(T_w\) in \(P^K\) is controlled by the coefficient of \(T_{uw}\) in \(T_a^KT_u\) (their difference is a positive fold polynomial, see [[degree-no-cancellation|no cancellation of leading terms]]; Lean uses “zero or with positive leading coefficient”). By [[closed-coefficient|the cyclicity of the trace]] and since \(u\,w\,u^{-1}\) is reduced, the latter equals the coefficient of \(T_{uwu^{-1}}\) in \(T_a^K\), whose degree is at most \((K-1)D\): a product of \(K\) factors involves only \(K-1\) multiplications, each raising the degree by at most \(D\).

Together,

\[
KD-L(w)\le(K-1)D,\qquad\text{i.e.}\qquad D\le L(w_J)\le N_L(W).
\]

## Intuition

In a finite parabolic subgroup the maximal degree can be read off at once: the coefficient of \(T_{w_J}\) grows at the rate \(L(w_J)\) in powers ([[longest-element-square]]). Compression moves the action of \(T_a\) near \(y\) into this finite world: take \(K\)-th powers, and estimate on one side by “each multiplication adds at most \(D\)” and on the other by “walking to the longest element in \(W_J\)”; comparing the two, the extra \(D\) is covered by \(L(w_J)\).

## Examples

**\(A_2\), \(L=\ell\)**: \(y=a=w_0\), \(u=e\), \(J=S\). Here \(p_h=f_{w_0,e,h}\), which equals 1 for \(h=w_0\) and vanishes otherwise, so \(P=T_{w_0}\). \(K=\ell(w_0)+1=4\), \(h=w_0\) has full support, and the coefficient of \(T_{w_0}\) in \(T_{w_0}^4\) has degree \(4\cdot3-3=9\); the upper bound is \((K-1)D=3\cdot3=9\). The two sides are equal, and \(D\le L(w_0)=3\).

**\(\widetilde A_1\), \(L=\ell\)**: \(D=1\), \(y=a=s\), \(u=e\), \(J=\{s\}\), \(P=T_s\), \(K=2\). \(T_s^2=1+\xi T_s\), and the coefficient of \(T_s\) is \(\xi\), of degree \(1=KD-L(w)\); the upper bound is \((K-1)D=1\).

## Role in the problem

This is the last step of the proof, giving the upper bound \(D\le N_L(W)\); together with the classical lower bound \(D\ge N_L(W)\) ([[nlw-lower-bound]]) it gives [[sharp-bound-theorem|the sharp bound theorem]]. It uses all of Proposition 5.5: \(y=u\,w_J\) provides the coset, and the reducedness of \(u\,w_J\,u^{-1}\) provides the upper bound. Lean items: [sharp-compression](#/lean/item/sharp-compression), and also [sharp-longest](#/lean/item/sharp-longest), [sharp-demazure](#/lean/item/sharp-demazure).

## Common pitfalls

- \(P\) is an element of the Hecke algebra of \(W_J\), not \(T_a\) itself in \(\mathcal H\); compression describes only the part of the action of \(T_a\) that lands back in the coset \(uW_J\).
- Full support is necessary: if \(h\) uses only some of the letters of \(J\), the powers of \(T_h\) never reach \(T_{w_J}\), and there is no lower bound to speak of.
- \(K=\ell(w_J)+1\) is merely a choice that is large enough, not an optimal one.

## Sources

- Tang 2026 §6, Lemma 6.1, Lemma 6.2, Proposition 6.3, Lemma 6.4, Lemma 6.5, Proposition 6.6, Lemma 6.7.
- Lean: `LusztigBound/Sharp/Longest.lean`, `LusztigBound/Sharp/Demazure.lean`, `LusztigBound/Sharp/Compression.lean`.
