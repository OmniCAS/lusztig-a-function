This page is for mathematicians who do not read Lean: how the results of this site are stated in Lean, how to read such a statement as ordinary mathematics, and which parts a human has to read and trust. The example is the main statement, Lusztig 2003 Conjecture 13.4 (Conjecture 1.1 in the paper of Chen–Hu). Its Lean form is taken from `lean/Challenge/Sharp.lean`; only the line breaks are changed below.

## The main statement

```lean
theorem LusztigBound.sharp_bound
    {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} [Finite B]
    (cs : CoxeterSystem M W) (L : LusztigBound.WeightFunction cs)
    (H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H] (hb : LusztigBound.HeckeBasis cs L H)
    {x y z : W} {n : ℤ}
    (h : (hb.structConst x y z).coeff n ≠ 0) :
    n ≤ (LusztigBound.nL cs L : ℤ)
```

**Read as mathematics.** Let \((W,S)\) be a Coxeter system of finite rank, \(L\) a positive weight function, \(H\) the Hecke algebra of \((W,S,L)\) with standard basis \(T_w\), and \(T_xT_y=\sum_zf_{x,y,z}T_z\). If the coefficient of \(v^n\) in \(f_{x,y,z}\) is nonzero, then \(n\le N_L(W)\). In other words,

\[
v^{-N_L(W)}f_{x,y,z}\in\mathbb Z[v^{-1}]\qquad\text{for all }x,y,z\in W .
\]

## Term by term

- `{B : Type u}`: a set \(B\) indexing the simple reflections, \(S=\{s_i\mid i\in B\}\). The `u` in `Type u` is a “universe level”, a bookkeeping device for the size of sets; it can be ignored when reading.
- `{W : Type v} [Group W]`: a group \(W\).
- `{M : CoxeterMatrix B}`: a Coxeter matrix \(M=(m_{ij})_{i,j\in B}\) (Mathlib writes \(m_{ij}=0\) for \(\infty\)).
- `[Finite B]`: \(B\) is finite, i.e. the rank is finite.
- `(cs : CoxeterSystem M W)`: \(W\) is the Coxeter group with Coxeter matrix \(M\), i.e. an isomorphism \(W\cong\langle s_i\mid(s_is_j)^{m_{ij}}=1\rangle\) is given. `cs.simple i` is \(s_i\), `cs.length w` is \(\ell(w)\).
- `(L : WeightFunction cs)`: a positive weight function \(L:W\to\mathbb N\): \(L(ww')=L(w)+L(w')\) whenever \(\ell(ww')=\ell(w)+\ell(w')\), and \(L(s)>0\).
- `(H : Type w) [Ring H] [Algebra ℤ[T;T⁻¹] H]`: a ring \(H\) that is also an algebra over \(\mathcal A=\mathbb Z[v,v^{-1}]\). `ℤ[T;T⁻¹]` is Mathlib's notation for the ring of Laurent polynomials; **its `T` is the \(v\) of the paper and has nothing to do with \(T_w\)**.
- `(hb : HeckeBasis cs L H)`: \(H\) is the Hecke algebra of \((W,S,L)\), i.e. it has an \(\mathcal A\)-basis \((T_w)\) indexed by \(W\) with \(T_wT_{w'}=T_{ww'}\) (when \(\ell(ww')=\ell(w)+\ell(w')\)) and \(T_s^2=(v^{L(s)}-v^{-L(s)})T_s+T_e\).
- `hb.structConst x y z`: the structure constant \(f_{x,y,z}\in\mathcal A\), the coefficient in the expansion of \(T_xT_y\) in the basis \((T_z)\).
- `(…).coeff n`: the coefficient of \(v^n\) in a Laurent polynomial.
- `(h : … ≠ 0)`: a hypothesis named `h`: the coefficient of \(v^n\) in \(f_{x,y,z}\) is nonzero.
- `LusztigBound.nL cs L`: \(N_L(W)=\max\{L(w_I)\mid I\subseteq S,\ W_I\ \text{finite}\}\), where \(w_I\) is the longest element of \(W_I\).
- `n ≤ (… : ℤ)` after the last colon: the conclusion \(n\le N_L(W)\); `(… : ℤ)` only views a natural number as an integer.

## General reading rules

1. The format is `theorem name (objects and hypotheses) : conclusion`. Everything before the last colon is “let …”, everything after it is “then …”.
2. `x : W` reads \(x\in W\); `h : P` (with `P` a proposition) reads “assume P”, and `h` is the name of this hypothesis.
3. The three kinds of brackets make no mathematical difference: round brackets are objects or hypotheses given explicitly, curly brackets are objects that can be inferred from the context, square brackets are “structure” hypotheses; for example `[Group W]` says that \(W\) carries a group structure.
4. Dot notation such as `hb.structConst` means “the `structConst` determined by `hb`”; the prefix `LusztigBound.` is only a namespace.

## Two questions mathematicians usually ask

- **Why “any \(H\) satisfying the conditions” rather than “the Hecke algebra”?** The two multiplication rules already determine all structure constants, so the statement holds for every such \(H\); a separate theorem, `exists_hecke_algebra`, proves that such an \(H\) exists, so the statement is not vacuous.
- **How is \(N_L(W)\) defined?** In Lean it is defined as the supremum (`sSup`) of the set \(\{L(w_I)\}\); a separate theorem, `nL_isGreatest`, proves that in finite rank it is indeed the maximum.

## The two companion statements

- `theorem_1_3` (Chen–Hu's main theorem, `lean/Challenge/Main.lean`): the conclusion is `∃ N : ℕ, ∀ H …, hb.IsBound N`, i.e. there is an \(N\) that is a bound for every Hecke algebra \(H\). Unfolded, `hb.IsBound N` says “the coefficient of \(v^n\) in some \(f_{x,y,z}\) is nonzero \(\Rightarrow\) \(n\le N\)”.
- `sharp_bound_isLeast` (`lean/Challenge/Sharp.lean`): the conclusion is `IsLeast {N : ℕ | hb.IsBound N} (nL cs L)`, i.e. \(N_L(W)\) is the least of all bounds, that is, \(\max_{x,y,z}\deg f_{x,y,z}=N_L(W)\).

## What a human has to read and trust

In the statement files (the directory `lean/Challenge/`) the proof is written as `sorry`, which means “no proof given here”; the complete proofs are in the files of the same name in `lean/Solution/`. comparator checks three things: the statements on both sides are identical; the proofs pass the Lean kernel; and only the three standard axioms (`propext`, `Quot.sound`, `Classical.choice`, i.e. ordinary classical mathematics) are used. So what a human has to read is only the statements and the definitions they use: `Defs/Hecke.lean` (76 lines), `Defs/Conjecture.lean` (55 lines), and for the Kazhdan–Lusztig part also `Defs/KL.lean` (51 lines). These trusted definitions are all in `lean/LusztigBound/Defs/`, so what has to be read are the two directories `lean/Challenge/` (statements) and `lean/LusztigBound/Defs/` (definitions); the files in these two directories import nothing else from this repository (apart from `LusztigBound/Defs/` itself), and the export script of the registry checks this. The proofs themselves need not be read by anyone.

How a single concept is defined in Lean is shown in the section “In Lean” at the end of its concept page, for example [the Hecke algebra](#/c/hecke-algebra). All certified statements are listed by the items of the paper in the [formalization overview](#/lean); the item page of the main statement is [the certified statements of Conjecture 1.1](#/lean/item/sharp-bound), and how the proof goes is explained in [The proof of the sharp bound](#/sharp-guide).
