Neither of the two main theorems this site explains is LeanProver's. Boundedness was proved by Chen–Hu (Invent. Math. 2026). The sharp bound was proved by Qiyue Tang in a preprint that has not yet been refereed. LeanProver's main work is the formalization of both in Lean, checked by comparator; as far as we could find, it is so far the only independent check of Tang's proof.

This page lists separately what LeanProver obtained beyond the formalization, how reliable each item is, and whether the literature has it. **The literature check was done on 2026-11-19. Its scope is listed at the end of the page, and it is not exhaustive: "not found" below only means "not found within that scope".**

## Summary

| Result | Kind | Reliability | Literature |
| --- | --- | --- | --- |
| Boundary roots are simple: a short proof | A new proof of a known result (Tang 2026 Prop 5.5) | Certified in Lean | Not found |
| \(\tilde P\) fails for unequal parameters | Counterexample | Certified in Lean for \(B_2\) and \(B_3\); computed for \(G_2\) | No record found |
| \(\tilde P_=\) fails for \(B_3\) | Counterexample | Certified in Lean | No record found |
| Lusztig 2003 §14.13 lacks P7 among its premises | Completing a list of premises | Certified in Lean (with the completed premises) | Not changed in the 2014 revision; no erratum found |
| The local sharp bound | Generalization | Certified in Lean | Not found; other local bounds exist in the affine case |
| Arbitrary rank | Generalization | Certified in Lean | Not found |
| Signed weights (nonzero) | Generalization | Certified in Lean | Not searched for |
| Several parameters: the Newton polytope | Generalization | Key inequality certified in Lean; the multiparameter statement itself is a written argument | Not found |
| The sandwich statement (any positive weight) | Consequence | Certified in Lean | Not found in general; the technique is from Xi 2012 |
| Other proofs of two classical facts | New proofs of known results | Certified in Lean | Not searched for |

"Certified in Lean" means that the statement is in the trusted files and comparator checks the proof; see [Appendix A](#/lean-reading). Only one item is not fully formalized: the case of several parameters. Its key inequality is certified, and the step from it to the multiparameter Hecke algebra is a written argument (A3 of [Where the problem goes next](#/extensions-guide)). Only we have checked that step; nobody else has read it.

## Boundary roots are simple: a short proof

**Whose result.** Proposition 5.5 of Tang 2026 says that the shortest extremal \(y\) can be written \(y=u\cdot w_J\) with \(W_J\) finite. The key step of its proof is that every boundary root of the continuation cone is simple.

**What we did.** To get from "boundary roots are fold roots" to this step, Tang 2026 uses Lemma 4.5, Propositions 4.6, 5.1, Lemmas 5.2, 5.3 and Theorem 5.4. That route depends on Dyer's theory of reflection subgroups, on "a finite subgroup lies in a conjugate of a finite parabolic subgroup", on the Bruhat subword property, and on joins in the weak order of subsets with an upper bound. During the formalization LeanProver replaced it by a direct induction on \(\ell(d)\). The induction uses only standard facts about finite parabolic subgroups: the length of the longest element, and the additivity of length for minimal coset representatives. It takes about 460 lines of Lean; a formalization along the paper would, by our estimate, take more than 3000. It is explained in [[boundary-simple-roots|Boundary roots are simple]].

**Literature.** Parkinson–Yau 2022 study the boundary roots of cone types systematically (Theorems 2.6, 2.8, Corollary 2.7, Proposition 6.4): their characterization, the minimal description by half-spaces, ultra-low elements. But they do not characterize the cone types all of whose boundary roots are simple, and they do not have this induction. Yau 2024, on gates and Garside shadows, does not either. The hypothesis of the induction is stronger than Parkinson–Yau's \(\partial T\subseteq\Phi^1(x)\): every boundary root must be the descent root of some element with the same cone type. So the induction does not follow directly from their results. For example, in \(A_2\) we have \(T(st)=\{e,s\}\): both boundary roots \(\alpha_t\) and \(\alpha_s+\alpha_t\) lie in \(\Phi^1\), but the second is not simple.

**How to say it.** "A shorter proof of Proposition 5.5 of Tang 2026, verified in Lean." The result is still Tang's.

## P̃ fails for unequal parameters

**Background.** Lusztig 2003 §14.3 introduces an auxiliary statement \(\tilde P\): if \(\gamma_{x,y,z^{-1}}\ne0\) and \(z'\leftarrow_Lz\), then there is an \(x'\) such that the coefficient of \(v^{a(z)}\) in \(h_{x',y,z'}\) is nonzero. Lusztig 2003 §14.4–14.14 show that \(\tilde P\), P1, P2 and P3 imply P4–P14. Lusztig 2003 §15 proves \(\tilde P\) for equal parameters, using positivity. The book does not list \(\tilde P\) among the conjectures.

**What we found.**

- \(\tilde P\) fails for \(B_2\) with \(L(s)=1\), \(L(t)=2\), at \((x,y,z,z')=(sts,\ st,\ st,\ tst)\). This example has been checked by hand and is certified in Lean: for every such \(B_2\), every Hecke algebra and its Kazhdan–Lusztig datum, \(\tilde P\) fails, by a finite computation in the kernel ([formalization item](#/lean/item/conj-p-tilde-b2)). \(\tilde P\) also fails for \(B_3\); this follows in Lean from the counterexample to \(\tilde P_=\) below (\(\tilde P\) implies \(\tilde P_=\)). The unequal-parameter case of \(G_2\) has counterexamples too (computed).
- The weaker form \(\tilde P_=\), which asks only for the cases with \(a(z')=a(z)\), has 8 counterexamples for \(B_3\) when the generator on the double bond has weight 2 and the other two have weight 1. An example is \((x,y,z,z')=(stsus,\ sust,\ stu,\ tstu)\). This example is certified in Lean (a kernel computation, [formalization item](#/lean/item/conj-p-tilde-eq-b3)); that there are exactly 8 counterexamples is only a computation, reproduced by two independent programs. \(\tilde P_=\) is a weakening written down by this project; it is not in Lusztig's book.
- So for general weight functions the route "\(\tilde P\), P1, P2, P3 imply P4–P14" does not work. Lusztig's deductions themselves are correct.
- Details are in [What P1–P15 say](#/p1-p15-guide) and in D4 of [Where the problem goes next](#/extensions-guide).

**Literature.** None of the known proofs for unequal parameters takes this route. The full text of Geck 2011 (arXiv:0711.2522) does not mention \(\tilde P\), and Guilhot–Parkinson and Xie use other methods. The literature often says that there is no positivity for unequal parameters, but we found no counterexample to \(\tilde P\) written down. People who know the field may well know that this route fails without having written it down.

## Lusztig 2003 §14.13 lacks P7 among its premises

In the book, 14.13 reads "\(\tilde P\), P2, P3, P4, P6, P8 ⟹ P13", but its argument uses the cyclic symmetry P7 twice (the text says "by P8"). The Lean statement `p13_of_ptilde_p2_p3_p4_p6_p7_p8` lists P7 as a premise and is proved. The 2014 revision (arXiv:math/0208154v2, the latest version) thanks Geck and Grinberg in its preface for lists of corrections, but this point is unchanged, and we found no other erratum. **One premise is missing from the list; the conclusion of the book is not wrong.**

## Three generalizations

All three follow from the sharp bound; their written proofs are in A1–A3 of [Where the problem goes next](#/extensions-guide). The first two are proved in Lean and certified by comparator, without assuming \(S\) finite (formalization items [local sharp bound](#/lean/item/ext-local-bound) and [arbitrary rank](#/lean/item/ext-arbitrary-rank)); for the third, the key inequality is certified and the translation to the multiparameter algebra is a written argument.

- **The local sharp bound:** \(\deg f_{x,y,z}\le N_L(W_{\mathrm{supp}(x)\cap\mathrm{supp}(y)})\). Affine Weyl groups have local bounds of another form: Theorem 2.4 of Guilhot 2008 gives a bound that depends on \(x,y\) and is computed from separating hyperplanes, and Bremke gives a bound on the degree in the \(\xi_s\). We have not seen a bound of this form, defined by supports, that holds for general Coxeter groups.
- **Arbitrary rank:** when \(S\) may be infinite, \((W,S,L)\) is bounded if and only if \(N_L(W)<\infty\), and then \(N_L(W)\) is the least bound. Lusztig, Chen–Hu and Tang all treat finite rank only, and we found no discussion of infinite rank.
- **Several parameters:** in the Hecke algebra with general parameters, the Newton polytope of every structure constant lies in \(\mathrm{conv}\{e_I\}-\mathbb R_{\ge0}^k\). We have not seen this form. The key inequality is certified in Lean: for every positive weight, the weight of a deletion sequence is at most some \(L(w_K)\), with equality attained at each \(e_K\) ([formalization item](#/lean/item/ext-deletion-weight)); the step from it to the multiparameter algebra is a written argument.

The first two are direct consequences; their value is in putting the sharp bound in its most general setting. For the third, the remaining step is a written argument. In addition, nonzero signed weights are certified: the structure constants for the weight \(\varepsilon L\) are \(\varepsilon(x)\varepsilon(y)\varepsilon(z)f_{x,y,z}\), and the local sharp bound holds for them ([formalization item](#/lean/item/ext-signed-weights)); zero weights have not been checked.

## The sandwich statement

For every positive weight \(L\): if \(W_I\) is finite and \(L(w_I)\) is a bound (so \(L(w_I)=N_L(W)\)), then \(\ell(xw_Iy)=\ell(x)+\ell(w_I)+\ell(y)\) for all minimal coset representatives \(x\in W^I\), \(y\in{}^IW\) ([[sandwich-necessary]], which first stated only the equal-parameter case). Together with the sharp bound, it holds for every Coxeter group of finite rank and every positive weight, and also when \(S\) is infinite ([[sandwich-open-question]]). The proof uses positivity in \(\mathbb N[\xi_s]\), the same technique as the proof of Theorem 1.5 of Xi 2012; the conjecture of Xi 2012 §1.8 on the shape of the lowest two-sided cell points the same way. We have not seen it in the literature as a general statement. This general form (any rank, any positive weight) is proved in Lean and certified by comparator (`sandwich`, [formalization item](#/lean/item/ext-sandwich)). The case of affine Weyl groups with equal parameters may already be contained in Shi's description of the lowest two-sided cell (Xi 2012 §1.8 says his conjecture was motivated by Shi's work); we have not read Shi's papers.

## Other proofs of two classical facts

In formalizing the basic facts of Lusztig 2003, two of them were proved differently from the book. 5.4(a) for \(x=1\) uses the weight filtration, valuations and the symmetry of \(\mathrm{ind}(c_w)\) under \(v\mapsto v^{-1}\). 6.6(b) uses a uniqueness argument without μ. The facts are classical; we did not search for whether these proofs are already known.

## Not ours, or not new

These items appear on the site and are easy to mistake for results of this project:

- **The existence of the lowest two-sided cell.** Every \((W,S,L)\) of finite rank with positive weights has a lowest two-sided cell, and it contains \(\{z\mid a(z)=N_L(W)\}\) ([[lowest-two-sided-cell]]). "Conjecture 13.4 ⟹ lowest two-sided cell" is a theorem of Xi 2012 (\(L=\ell\)) and Xie 2017 (general \(L\)), and Chen–Hu §1.1(4) already points out this implication. It now holds unconditionally because of Tang's theorem; it is not our deduction. This step (any positive weight, any rank) is now certified in Lean; the argument is Xi's, and what is new is only that it holds unconditionally and is machine-checked ([formalization item](#/lean/item/ext-lowest-cell)). Whether the lowest cell is exactly \(\{a=N_L(W)\}\), and whether it equals the set of all \(x\cdot w_I\cdot y\), is still the conjecture of Xi 2012 §1.8.
- **The top coefficient can be 2.** In affine \(\tilde A_2\), \(f_{x,x,x}=2\xi^3+\xi\) (D2). When the bound is \(N\), the coefficient of \(v^N\) in \(f_{x,y,z}\) is a \(\gamma\). On the lowest two-sided cell of an affine Weyl group the \(\gamma\) are tensor product multiplicities of representations of the dual group (work of Xi), and these can exceed 1. So this is an instance of a known phenomenon. The equation itself is certified in Lean ([formalization item](#/lean/item/ext-affine-a2)).
- **Conjecture D1 (\(\Omega\subseteq\Lambda\)).** It is half of the conjecture of Xi 2012 §1.8, and Gao also proposed it for rank 3. Our part is only to restate it in terms of structure constants of the standard basis and to give numerical evidence.
- **Standard parabolic subgroups are Coxeter systems.** This is a classical result of Bourbaki (*Lie groups and Lie algebras*, Chapter IV), and the local sharp bound uses it; here it is only formalized.
- **Conjecture D3.** It follows directly from P12 and the sharp bound, so it should not count as a result.
- **The computations before the proof** ([Appendix C](#/book/exploration)): the certificate for Example 5.3 for all positive weights, the sandwich check of 6,270,858 classes of rank 4 matrices, the symbolic templates for the tail of large labels. They were evidence at the time. Now they are special cases of the sharp bound, kept only as a record of the work.

## Scope of the literature check

- **Read in full or in the relevant sections:** §14 of the 2014 revision v2 of Lusztig 2003; Parkinson–Yau 2022 §2.2, §6, §7; Xi 2012 §1; Geck 2011; Guilhot 2008 §2; Chen–Hu v10 §1.1; the introduction and references of Tang 2026.
- **Abstracts only:** Yau 2024 (arXiv:2410.22599), Xie 2015 (arXiv:1509.05991), Gao 2016 (arXiv:1607.02286), Xi 2015 (arXiv:1506.00476), Dos Santos–Parkinson 2026 (arXiv:2611.07439).
- **Web searches:** more than ten. They found no other proof of Conjecture 13.4 and no review of Tang's preprint.
- **Not checked:** the books of Bonnafé 2017 and Geck–Jacon 2011, the original paper of Xie 2017, and the literature in Chinese.

Before the two items on \(\tilde P\) and Lusztig 2003 §14.13 are cited outside this site, it would be best to have someone who knows the cell theory of unequal parameters look at them.
