/-
The weights of deletion sequences: the support-function form of the Newton polytope statement.

For a reduced word `ω` and a deletion sequence `I` for `(x, ω)`, the weight
`∑_{i ∈ I} L(s_i)` is at most `L(w_K)` for the longest element `w_K` of some finite `W_K`
(`posWeight_le_of_isDeletionSequence`); for a reduced word of a longest element `w_K`, all
positions form a deletion sequence, of weight `L(w_K)` (`isDeletionSequence_range_of_isLongest`).

Proof of the first: by (1.2), `f_{x,y,z_I} = ∑ ξ_{I'}` over the deletion sequences `I'` with
`z_{I'} = z_I`; every `ξ_{I'}` is monic of degree the weight of `I'`, so there is no cancellation
and `f_{x,y,z_I}` has a term of degree at least the weight of `I`; the local sharp bound applies.
-/
import LusztigBound.Extensions.LocalBound
import LusztigBound.Bounds.Bounds
import LusztigBound.Bounds.Parabolic
import LusztigBound.Reduction.HeckeExistence
import LusztigBound.Sharp.Positive

namespace LusztigBound

open scoped LaurentPolynomial

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- **The weight of a deletion sequence** is at most `L(w_K)` for some finite `W_K`. -/
theorem posWeight_le_of_isDeletionSequence (cs : CoxeterSystem M W) (L : WeightFunction cs)
    (x : W) (ω : List B) (hω : cs.IsReduced ω) (I : Finset ℕ) (hI : IsDeletionSequence cs x ω I) :
    ∃ (K : Set B) (w : W), (parabolic cs K : Set W).Finite ∧ IsLongest cs K w ∧
      ∑ i ∈ I, (ω[i]?).elim 0 (fun b => L (cs.simple b)) ≤ L w := by
  classical
  obtain ⟨H, _, _, ⟨hb⟩⟩ := exists_heckeBasis cs L
  set z := x * cs.wordProd (deleteFrom I 0 ω)
  have hf := hb.repr_basis_mul_basis_wordProd x z ω hω
  set g : Finset ℕ → ℤ[T;T⁻¹] := fun I' =>
    if x * cs.wordProd (deleteFrom I' 0 ω) = z then L.xiProd ω I' else 0 with hg
  have htop : ∀ I' : Finset ℕ, Top (L.xiProd ω I') (L.posWeight ω I') := fun I' =>
    ⟨by rw [(L.coeff_xiProd ω I').1]; exact one_pos, fun k hk => (L.coeff_xiProd ω I').2 k hk⟩
  have hpos : ∀ I' ∈ deletionSequences cs x ω, PosLead (g I') := by
    intro I' _
    simp only [hg]
    split_ifs
    · exact (htop I').posLead
    · exact Or.inl rfl
  have hmem : I ∈ deletionSequences cs x ω := mem_deletionSequences.mpr hI
  have hgI : g I = L.xiProd ω I := by simp [hg, z]
  have hsum : PosLead (∑ I' ∈ deletionSequences cs x ω, g I') := PosLead.sum hpos
  have hdeg : ∀ n : ℤ, DegLE (∑ I' ∈ deletionSequences cs x ω, g I') n →
      (L.posWeight ω I : ℤ) ≤ n := by
    intro n hn
    have := PosLead.degLE_of_sum hpos hn hmem
    rw [hgI] at this
    exact (htop I).le_of_degLE this
  rcases hsum with h0 | ⟨d, hd⟩
  · exfalso
    have := hdeg (L.posWeight ω I - 1) (by rw [h0]; intro k _; simp)
    omega
  · have hle := hdeg d hd.2
    have hne : (hb.structConst x (cs.wordProd ω) z).coeff d ≠ 0 := by
      rw [HeckeBasis.structConst, hf]
      exact hd.1.ne'
    obtain ⟨K, w, -, hfin, hlong, hn⟩ :=
      hb.local_bound (mem_parabolic_univ (cs := cs) x) (mem_parabolic_univ (cs := cs) _) hne
    refine ⟨K, w, hfin, hlong, ?_⟩
    change L.posWeight ω I ≤ L w
    omega

/-- **For a longest element** `w = w_K` and a reduced word `ω` of it, all positions form a
deletion sequence for `(w, ω)`, and its weight is `L(w)`. -/
theorem isDeletionSequence_range_of_isLongest (cs : CoxeterSystem M W) (L : WeightFunction cs)
    {K : Set B} {w : W} (hw : IsLongest cs K w) (ω : List B) (hω : cs.IsReduced ω)
    (hw' : cs.wordProd ω = w) :
    IsDeletionSequence cs w ω (Finset.range ω.length) ∧
      ∑ i ∈ Finset.range ω.length, (ω[i]?).elim 0 (fun b => L (cs.simple b)) = L w := by
  subst hw'
  have hletters := mem_of_mem_reduced_word cs ω hω hw.1
  have hdel : ∀ i, deleteFrom (Finset.range ω.length) 0 (ω.take i) = [] := fun i =>
    deleteFrom_eq_nil _ 0 fun j _ hj => Finset.mem_range.mpr (by
      have := List.length_take_le' i ω
      omega)
  refine ⟨fun i hi => ?_, L.posWeight_range ω hω⟩
  have hi' : i < ω.length := Finset.mem_range.mp hi
  refine ⟨hi', ?_⟩
  rw [hdel i, cs.wordProd_nil, mul_one]
  exact hw.isRightDescent (hletters _ (List.getElem_mem hi'))

end LusztigBound
