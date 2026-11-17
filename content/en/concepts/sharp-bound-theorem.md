## Statement

Let \((W,S,L)\) be a positively weighted Coxeter group of finite rank, and write \(T_xT_y=\sum_zf_{x,y,z}T_z\). Then

\[
\max_{x,y,z\in W}\deg_vf_{x,y,z}=N_L(W)=\max\{L(w_I)\mid I\subseteq S,\ W_I\ \text{finite}\}.
\]

That is, \(N_L(W)\) is a bound, and it is the least bound: Lusztig's Conjecture 13.4 (Conjecture 1.1 in the paper of Chen–Hu, see [[lusztig-conjecture-13-4]]) holds. By Lusztig 2003 Lemma 13.5 and its converse (both certified in Lean on this site), the same number is also the maximal degree of the structure constants of the Kazhdan–Lusztig basis, so the [[a-function|\(a\)-function]] satisfies \(a(z)\le N_L(W)\), with equality for some \(z\).

**Status.** The theorem is proved in Lean and certified by comparator ([Lean item](#/lean/item/sharp-bound)). The proof follows Qiyue Tang's preprint *Lusztig's sharp bound for Hecke algebras* (hexagon:2611.00210, not refereed), with the part leading to Proposition 5.5 replaced by a direct induction found during the formalization for this site ([[boundary-simple-roots]]). No errors were found in the parts that follow Tang. In the replaced part, all statements are now certified: Propositions 4.6, 5.1 and Theorem 5.4 are proved by this induction, and Lemmas 4.5, 5.2 and the existence part of Lemma 5.3 are proved separately (Lean confirms the statements). Of the paper's own proofs, only those of Lemma 4.5 and of the existence part of Lemma 5.3 are formalized; the “greatest common suffix” part of Lemma 5.3 is not formalized. The result is verified by the formalization, not settled by published literature.

## Intuition

The two directions have entirely different origins. The lower bound is a concrete computation: the coefficient of \(T_{w_I}\) in \(T_{w_I}T_{w_I}\) has degree exactly \(L(w_I)\) ([[nlw-lower-bound]]). The upper bound is an extremal argument: take a closed coefficient of maximal degree and the shortest \(y\); minimality forces \(y\) into the shape \(u\,w_J\), and the problem is then compressed into the finite group \(W_J\), where the maximal degree cannot exceed \(L(w_J)\).

## Examples

- **Finite groups**: \(N_L(W)=L(w_0)\), attained at \(T_{w_0}T_{w_0}\) (Lusztig 2003 Lemma 13.3; in \(A_2\), \(f_{w_0,w_0,w_0}=\xi^3+\xi\)).
- **\(\widetilde A_1\), \(L(s)=1,\ L(t)=2\)**: \(N_L(W)=L(t)=2\), attained at \(T_tT_t\) ([case](#/case/affine-a1-unequal)).
- **Chen–Hu's Example 5.3**: \(N'(W)\ge7>6=N(W)\); the Chen–Hu bound is not sharp there, while the maximal degree is exactly \(N(W)=6\) ([[example-5-3]]).

## Role in the problem

This is the highest of the [[bound-hierarchy|three levels]], and the answer to the question this site is built around. The proof consists of five parts and ten steps; see [The proof of the sharp bound](#/sharp-guide):

1. closed coefficients and the shortest \(y\) ([[degree-no-cancellation]], [[closed-coefficient]]);
2. paths and cones ([[fold-paths]], [[cone-boundary]], [[maximal-path-cone]]);
3. the boundary roots are fold roots ([[boundary-fold-roots]]);
4. the boundary roots are simple, and \(y=u\,w_J\) ([[boundary-simple-roots]], [[tang-prop-5-5|Proposition 5.5]]);
5. parabolic compression ([[parabolic-compression]]) and the lower bound.

The proof uses Chen–Hu's Theorem 1.3 ([[chen-hu-main-theorem]]) only to guarantee that the maximal degree exists; only the two papers together give a complete proof.

The four statements certified by comparator: `conjecture_1_1`, `sharp_bound`, `sharp_bound_attained`, `sharp_bound_isLeast`. The consequences for the \(a\)-function have their own set of certified statements ([Lean item](#/lean/item/a-function)).

## Common pitfalls

- “Tang proved the conjecture” and “this site verified the conjecture” must be stated separately: the preprint has not been refereed, and the verification on this site is a formal verification, which moreover replaces one part of the proof.
- The theorem is about the structure constants of the standard basis; the conclusion for the \(a\)-function needs in addition Lusztig 2003 Lemma 13.5 (for the upper bound) and its converse (for equality).
- \(N_L(W)\) (the sharp bound) and \(N'_L(W)\) (the Chen–Hu bound) are different quantities.

## Sources

- Tang 2026 Theorem 1.1, §1.4.
- The conjecture: Lusztig 2003 §13.4; existence: Chen–Hu v10 Theorem 1.3.
- Lean: `LusztigBound/Sharp/Main.lean`; the trusted statements are in `Challenge/Sharp.lean`.
