## Content

Let \(\operatorname{B}\) be a [[bilinear-form]] on a real vector space \(V\), and let \(\alpha\in V\) satisfy \(\operatorname{B}(\alpha,\alpha)=1\). The linear reflection with respect to \(\operatorname{B}\) is

\[
\sigma_\alpha(v)=v-2\operatorname{B}(\alpha,v)\,\alpha .
\]

It satisfies: \(\sigma_\alpha(\alpha)=-\alpha\); it fixes pointwise the hyperplane \(H=\{v:\operatorname{B}(\alpha,v)=0\}\) (this is a hyperplane because \(\operatorname{B}(\alpha,\alpha)=1\ne0\)), and \(V=\mathbb R\alpha\oplus H\); \(\sigma_\alpha^2=\mathrm{id}\), \(\det\sigma_\alpha=-1\); it preserves \(\operatorname{B}\): \(\operatorname{B}(\sigma_\alpha u,\sigma_\alpha v)=\operatorname{B}(u,v)\); and \(\sigma_{-\alpha}=\sigma_\alpha\).

On the dual space \(V^*\), the contragredient action satisfies \(\langle\sigma_\alpha f,v\rangle=\langle f,\sigma_\alpha v\rangle\). Hence \(\sigma_\alpha\) fixes \(\{f:\langle f,\alpha\rangle=0\}\) pointwise, and \(\langle\sigma_\alpha f,\alpha\rangle=-\langle f,\alpha\rangle\), i.e. it interchanges the two open half-spaces on either side of this hyperplane.

## Intuition

In the Euclidean plane this is just reflection in a mirror. In general \(\operatorname{B}\) may be degenerate or indefinite, and “reflection” is meant relative to \(\operatorname{B}\): it still turns \(\alpha\) into \(-\alpha\) and fixes a hyperplane, but this hyperplane need not be perpendicular to \(\alpha\) in the Euclidean sense.

## Examples

- \(\mathbb R^2\) with the standard inner product and \(\alpha=(1,0)\): \(\sigma_\alpha(x,y)=(-x,y)\).
- Rank 2, \(m=3\): \(\operatorname{B}(\alpha_s,\alpha_t)=-\tfrac12\), so \(s(\alpha_t)=\alpha_t+\alpha_s=t(\alpha_s)\). The positive roots are exactly \(\alpha_s,\alpha_t,\alpha_s+\alpha_t\), corresponding to the three reflections of \(S_3\).
- Rank 2, \(m=\infty\): \(\operatorname{B}(\alpha_s,\alpha_t)=-1\), \(s(\alpha_t)=\alpha_t+2\alpha_s\), \(ts(\alpha_t)=2\alpha_s+3\alpha_t\), and there are infinitely many roots.

## Role in the problem

- [[geometric-representation]]: the generator \(s\) acts as \(\sigma_{\alpha_s}\); each reflection \(wsw^{-1}\) acts as \(\sigma_{w\alpha_s}\) (Chen–Hu v10 §2.1).
- In \(V^*\), \(\sigma_H\) fixes \(H\) and interchanges its two sides; this is the geometric basis for the way the [[repair-construction]] uses \(\sigma_n\) to flip some of the walls. The proof of Lemma 2.13 consists in computing the sign of \(\langle\sigma_Hf,\alpha_P\rangle=\langle f,\alpha_P\rangle-2\operatorname{B}(\alpha_P,\alpha_H)\langle f,\alpha_H\rangle\).
- Appendix B uses \(s\alpha=\alpha-2\operatorname{B}(\alpha,\alpha_s)\alpha_s\) repeatedly.

## Sources

- Humphreys 1990 §5.3.
- Chen–Hu v10 §2.1 equation (2.1), proof of Lemma 2.13, Appendix B.
