## Question

After the proof of the sharp bound, the page [Where the problem goes next](#/extensions-guide) proposes several generalizations and conjectures. The proof sketches are not formalized and the conjectures are not proved, so the first question is: do they hold on groups where everything can be computed directly?

1. The local sharp bound: \(\deg f_{x,y,z}\le N_L(W_{\mathrm{supp}(x)\cap\mathrm{supp}(y)})\), and the two variants given by the trace symmetry (test 1).
2. The shape of the extremal triples (Conjecture D1): when \(\deg f_{x,y,z}=N_L(W)\), does \(z\) always have the form \(x\cdot w_I\cdot y\) with \(L(w_I)=N_L(W)\) and lengths adding (test 2)?
3. The leading coefficient: when \(\deg f_{x,y,z}=N_L(W)\), is the coefficient of \(v^{N_L(W)}\) always 1 (test 3)?
4. The local bound for the \(a\)-function (Conjecture D3): \(a(z)\le N_L(W_{\mathrm{supp}(z)})\) (test 4, finite groups only).
5. \(\tilde P_=\): Lusztig's auxiliary statement \(\tilde P\) restricted to the case \(a(z')=a(z)\) (test 5, finite groups only).

## Method

- **Finite groups** (`candidates.py`): with the Hecke algebra code of the [numerical check of P1–P15](#/exp/p1-p15-small-groups) (`lean/scripts/check_p1_p15_small_groups.py`), \(f_{x,y,z}\), the Kazhdan–Lusztig basis, \(h_{x,y,z}\) and the \(a\)-function are computed directly over integer Laurent polynomials, and tests 1 to 5 are run on all \(x,y,z\).
- **Infinite groups** (`infinite_f.py`, `rank4.py`): Coxeter groups with \(m_{st}\in\{2,3,4,6,\infty\}\) are realized as Weyl groups of generalized Cartan matrices, with elements as integer matrices acting on the root lattice; \(s\) is a right descent of \(w\) if and only if \(w\alpha_s\) is a negative root. \(T_xT_y\) is computed for all \(x,y\) up to a given length, and tests 1 to 3 are run.
- **Samples in rank 4** (`rank4_sample.py`): \(x,y\) are drawn at random from a small ball; a second run draws them only from \(\Lambda\), which gives enough triples of degree \(N\). The random number generator starts from a fixed state, so a rerun draws the same samples.
- **Two examples**: `peq_detail.py` lists all counterexamples to \(\tilde P_=\) on \(B_3\); `coeff2.py` lists the shortest triples in \(\tilde A_2\) with leading coefficient 2.

## Scale and parameters

| Script | Groups and weights | Range |
|---|---|---|
| `candidates.py` | \(A_1\times A_1\), \(A_2\), \(A_3\), \(B_2\) with four weight functions, \(G_2\) with three, \(I_2(8)\), \(B_3\) with five; 16 cases | all elements |
| `infinite_f.py` | affine \(\tilde A_2\), \(\tilde C_2\) with three weight functions, \(\tilde G_2\) with two; hyperbolic \((3,3,4)\), \((4,4,4)\); \((2,4,\infty)\), universal, \((3,\infty,\infty)\); 11 cases, all of rank 3 | all \(x,y\) of length at most 6 to 8 |
| `rank4.py` | the group of Chen–Hu's Example 5.3 (three weight functions); a 4-cycle (labels 4, 3, 3, 3); another group of rank 4; 5 cases | all \(x,y\) of length at most 6 |
| `rank4_sample.py` | the group of Example 5.3 (three weight functions) and the 4-cycle | 4000 to 6000 pairs from a small ball; 20,000 pairs per case from \(\Lambda\) (pools of 16 to 109 elements, lengths at most 10 or 11) |

The generators of \(B_3\) are written \(t,s,u\), with \(t\) the one on the double bond, and weights as \((L(t),L(s),L(u))\). Each script takes less than half a minute on a laptop.

## Results

- **Test 1 (local sharp bound)**: no violation in the 32 cases.
- **Test 2 (extremal triples)**: no counterexample. The 11 cases of rank 3 have between 14 and 7359 triples of degree \(N\); the four rank-4 cases sampled from \(\Lambda\) give between 1505 and 3854 each (with repetitions).
- **Test 3 (leading coefficient)**: always 1 in the finite groups. In affine \(\tilde A_2\) (\(L=\ell\), \(N=3\)), 15 of the 1419 triples of degree 3 have coefficient 2; the shortest is \(x=y=z=s_0s_1s_0s_2s_0s_1s_0\), with \(f_{x,x,x}=2v^3-5v+5v^{-1}-2v^{-3}=2\xi^3+\xi\). Recomputing with four different reduced expressions of \(x\) gives the same result; this equation was later certified in Lean ([formalization item](#/lean/item/ext-affine-a2)).
- **Test 4 (local bound for the \(a\)-function)**: holds in all 16 finite cases.
- **Test 5 (\(\tilde P_=\))**: 8 counterexamples on \(B_3\) with \(L=(2,1,1)\); it holds in the other 15 cases. For example \((x,y,z,z')=(stsus,\ sust,\ stu,\ tstu)\): \(a=3\), \(\gamma_{x,y,z^{-1}}=1\), \(z'\leftarrow_Lz\), \(z\sim_Lz'\), and \(h_{x',y,z'}=0\) for every \(x'\). On the same groups the unrestricted \(\tilde P\) has counterexamples in every case with unequal parameters except the commutative \(A_1\times A_1\).

## Conclusions and limitations

- This is numerical evidence, not a proof. The local sharp bound has a proof sketch ([Where the problem goes next](#/extensions-guide), A1), which is not formalized.
- The rank-3 cases all lie in the known range (Gao's theorem covers rank 3); in rank 4 only two groups were tested, by sampling small balls rather than exhaustive search.
- The example with leading coefficient 2 refutes “the leading coefficient is always 0 or 1”; what the coefficient counts is not yet clear.
- The 8 counterexamples to \(\tilde P_=\) are a computation; on 2026-11-19 a second, independently written program reproduced them exactly. One of them, \((stsus,\ sust,\ stu,\ tstu)\), is certified in Lean (a kernel computation, [formalization item](#/lean/item/conj-p-tilde-eq-b3)). That there are exactly 8 has not been checked by hand and is not certified in Lean. They do not contradict Lusztig's reduction: the reduction is an implication, and \(\tilde P\) is an auxiliary statement that holds with equal parameters.

## Reproduce

```bash
cd scripts/experiments/extensions
python3 -B candidates.py
python3 -B infinite_f.py
python3 -B rank4.py
python3 -B rank4_sample.py
python3 -B peq_detail.py
python3 -B coeff2.py
```

The outputs are in `output/` in the same directory, one file per script.

## Sources

- Scripts: `scripts/experiments/extensions/` in this repository (`candidates.py`, `infinite_f.py`, `rank4.py`, `rank4_sample.py`, `peq_detail.py`, `coeff2.py`); the finite-group part uses `lean/scripts/check_p1_p15_small_groups.py`.
- The statements of the generalizations and conjectures: [Where the problem goes next](#/extensions-guide), and the project report `11-17-extensions.md`.
