## Definition

For \(w\in W\), the (right) **cone type** of \(w\) is

\[
\mathcal{T}(w)=\{v\in W : \ell(wv)=\ell(w)+\ell(v)\},
\]

i.e. the set of all elements that can be appended to \(w\) without any reduction taking place (written \(\mathcal{T}(w)\) to avoid confusion with the Hecke basis \(T_w\)). The set of all cone types is written \(\mathbb{T}=\{\mathcal{T}(w): w\in W\}\).

With Chen–Hu's [[inversion-set]] convention \(N(w)=\{\alpha>0: w\alpha<0\}\), one has the following equivalent characterizations (obtained from Parkinson–Yau Proposition 1.14 and Theorem 1.16 by converting the conventions; their \(\Phi(x)\) equals \(N(x^{-1})\) here):

\[
v\in\mathcal{T}(w)\iff N(w)\cap N(v^{-1})=\varnothing\iff v^{-1}\beta\in\Phi^+\ \ \forall\,\beta\in N(w).
\]

Moreover, it suffices to check the elementary roots:

\[
\mathcal{T}(w)=\{v : v^{-1}\beta\in\Phi^+\ \ \forall\,\beta\in N(w)\cap E\}.
\]

Reason: if \(\beta\in N(w)\) is not elementary, then it dominates some \(\gamma\ne\beta\), and \(\gamma\in N(w)\); and \(v^{-1}\gamma>0\) implies \(v^{-1}\beta>0\) (definition of dominance). Descending along dominance to a minimal element of \(N(w)\) finishes the argument.

## Intuition

Geometrically, \(N(w)\) is the set of walls separating \(C\) and \(w^{-1}C\). \(v\in\mathcal{T}(w)\) if and only if \(vC\) lies on the \(C\) side of all these walls, i.e. \(C\) lies on some shortest gallery from \(w^{-1}C\) to \(vC\). So a cone type is an intersection of half-spaces, and only the half-spaces of the elementary roots are needed.

Consequence: \(\mathcal{T}(w)\) is determined by \(E(w)=N(w)\cap E\) alone; by the finiteness of [[elementary-roots]], there are only finitely many cone types (Parkinson–Yau Corollary 1.26). Theorem 1 of Parkinson–Yau further proves that each cone type \(\mathcal{T}\in\mathbb{T}\) has a unique shortest representative \(m_{\mathcal{T}}\), and that it is a suffix of every \(w\) with \(\mathcal{T}(w)=\mathcal{T}\).

## Examples

**A₂**: direct verification gives

\[
\mathcal{T}(e)=W,\ \ \mathcal{T}(s)=\{e,t,ts\},\ \ \mathcal{T}(t)=\{e,s,st\},\ \ \mathcal{T}(st)=\{e,s\},\ \ \mathcal{T}(ts)=\{e,t\},\ \ \mathcal{T}(sts)=\{e\}.
\]

All 6 are distinct (in a finite group the longest element of \(\mathcal{T}(w)\) is \(w^{-1}w_0\), so the cone type determines \(w\)).

**Ã₁**: the reduced word of a non-identity element is unique and alternating. A \(w\) ending in \(s\) has \(E(w)=\{\alpha_s\}\) and \(\mathcal{T}(w)=\{e,t,ts,tst,\dots\}\); symmetrically for those ending in \(t\). Together with \(\mathcal{T}(e)=W\), there are 3 cone types, with shortest representatives \(e,s,t\).

**Ã₂**: Parkinson–Yau Figure 13 gives 16 cone types (number of gates \(|\Gamma|=16\)), whereas \(|E|=6\).

**Longest elements of spherical subsets**: for spherical \(I\), \(\mathcal{T}(w_I)={}^IW=\{v : \ell(sv)>\ell(v)\ \forall s\in I\}\).

## Role in the problem

The proof of the sharp bound is built on cone types too: Tang's continuation cone \(C(w)\) is \(\mathcal{T}(w)\), and the heart of the proof is the study of the boundary of the cone of the shortest \(y\) ([[cone-boundary]], [[boundary-simple-roots]]).

LeanProver's line of research on sandwich is built entirely on cone types. For spherical \(I\), the sandwich proposition “\(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\) for all \(x\in W^I,\ y\in{}^IW\)” is equivalent to “\(\mathcal{T}(xw_I)=\mathcal{T}(w_I)\) for all \(x\in W^I\)”; assuming further that \(\ell(w_I)=N(W)\), it is in turn equivalent to \(w_I\) being the unique shortest cone-type representative whose right descent set is exactly \(I\) ([[sandwich-cone-type]]). Since there are finitely many cone types, this becomes a finite problem that can be decided with the [[cone-type-automaton]].

## Common pitfalls

- Left/right conventions: this page uses the right cone type (\(v\) is appended on the right of \(w\)). Parkinson–Yau's formula reads \(\mathcal{T}(x^{-1})=\bigcap_{\beta\in\Phi(x)}H^+_\beta\); when substituting, convert to \(N\).
- The number of cone types is at most the number of distinct \(E(w)\), and can be strictly smaller: different \(E(w)\) can give the same cone type (174 versus 100 in Example 5.3).

## Sources

- Parkinson–Yau, Adv. Math. 398 (2022), arXiv:2107.09962, §1.7 (definition), Proposition 1.14, Theorem 1.16, Corollary 1.26, Theorem 1, Figure 13.
- Brink–Howlett, Math. Ann. 296 (1993).
- Project report `maximal-spherical-sandwich.md`, “An equivalent cone-type formulation”; literature note `library/parkinson-yau-2022-cone-types.md`.
