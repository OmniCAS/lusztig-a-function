## Question

Lusztig's conjectures P1–P15 are only stated in Lean, not proved. A mistake in a statement would raise no error: a proposition that is never proved can be wrong without anyone noticing. So the question is: on small groups where everything can be computed directly, do P1–P15 as written here hold, and do they agree with known results? And what about the auxiliary statement \(\tilde P\) (Lusztig 2003 14.3)?

## Method

The script `lean/scripts/check_p1_p15_small_groups.py` copies the Lean definitions one by one: the bar involution, the Kazhdan–Lusztig basis \(c_w\), the structure constants \(h_{x,y,z}\), the \(a\)-function, \(\gamma_{x,y,z}\), \(\Delta(z)\) and \(n_z\), the set \(\mathcal D\), the three preorders and the cells, P1–P15, \(\tilde P\). It computes directly in the Hecke algebra (Laurent polynomials with integer coefficients) and checks every statement for every group and weight function.

As a control there are four deliberately wrong variants: the inequality of P4 reversed; \(\gamma_{x,y,z}=\gamma_{y,z,x}\) replaced by \(\gamma_{x,y,z}=\gamma_{y,x,z}\); P8 without the inverses; P15 without the condition \(a(w)=a(y)\). A good test should make them fail.

## Scale and parameters

| Group | Weights \(L\) |
|---|---|
| \(A_1\) | \(1\), \(3\) |
| \(A_1\times A_1\) | \((1,2)\) |
| \(A_2\), \(A_3\), \(I_2(5)\) | equal parameters |
| \(B_2\) | \((1,1)\), \((1,2)\), \((2,1)\), \((1,3)\), \((2,3)\) |
| \(G_2\) | \((1,1)\), \((1,2)\), \((3,1)\), \((2,3)\) |
| \(B_3\) | \((1,1,1)\), \((2,1,1)\), \((1,2,2)\), \((3,1,1)\), \((3,2,2)\), \((5,2,2)\) |

(For \(B_3\) the first number is the weight of the generator on the double bond.) For \(B_3\) about 5 million coefficient identities of P15 are checked per weight function; the whole script takes about two minutes.

## Result

- P1–P15 hold in all cases.
- The four wrong variants fail on every non-commutative group tested.
- \(\tilde P\) holds in all equal-parameter cases; it has counterexamples for \(B_2\), \(G_2\), \(B_3\) with unequal parameters. The smallest one: \(B_2\), \(L(s)=1\), \(L(t)=2\), \((x,y,z,z')=(sts,st,st,tst)\), checked by hand and certified in Lean ([What P1–P15 say](#/p1-p15-guide), [formalization item](#/lean/item/conj-p-tilde-b2)).
- The script also evaluates, exactly as written in Lean, the 13 facts of the book in part A of `Challenge/Deductions.lean` (symmetry under inversion, the ideals of Lemma 8.2, \(a(1)=0\), the trace congruence 14.5(a) and others; see [the formalization of the reduction](#/lean/item/conj-p-reduction)); they hold in all cases. All 13 were later proved in Lean and certified by comparator.

## Conclusions and limitations

- This is not a proof: on these groups no error was found in the Lean statements, and the results agree with known results (symmetric groups with equal parameters, dihedral groups with any weights).
- \(\tilde P\) is an auxiliary statement in Lusztig's reduction, not one of the conjectures; its counterexamples only show that the route “P1, P2, P3 and \(\tilde P\) imply P4–P14” does not work for general weights, not that Lusztig's reduction is wrong. A brief search found no record of \(\tilde P\) failing; the search was not exhaustive.
- Only finite groups of rank at most 3 are covered.

## Reproduction

```bash
cd lean && python3 scripts/check_p1_p15_small_groups.py
```

## Sources

- Script: `lean/scripts/check_p1_p15_small_groups.py` in this repository.
- Statements: `lean/LusztigBound/Defs/Cells.lean`; the [P1–P15 group](#/lean/item/conj-p-statement) of the formalization list.
- Lusztig 2003 §14 (Conjectures 14.2, \(\tilde P\) in 14.3, the reduction 14.4–14.14).
