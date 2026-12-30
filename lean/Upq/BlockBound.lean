import Upq.DiagonalResidue

/-! # Endpoint counts and the image on a highest line -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
open Filter Topology
variable {s b : ℤ} {j : Fin n}

namespace Opposition
variable (ht : tests D) (ha : A.Presents D) (hb : AtMost b D) (hc : b+1 < 2*s)
include ht ha hb hc

theorem count_bound_iff {P : Prop} (hl : L.Simple (A.γ-box j))
    {w : L.Bundle} (hw : w ∈ L.defining.weight A.γ)
    (hk : ∀ i k, i < k → L.defining.E i k w = 0) (h₀ : w ≠ 0)
    (hi : ∀ i < j, BlockEnd A.γ i → CountBound P (A.initial i) s) :
    CountBound P (A.initial j) s ↔
      (P → ∃ x ∈ L.defining.weight A.γ,
        A.H L.defining (A.P L s x) = A.H L.defining w) := by
  obtain ⟨r,a,hr,hn,hu,hf,_,hg⟩ := diagonal_residue_nonnegative ht ha hb hc hl hw hk h₀
  have hp : ∀ i k, i < k → A.γ i = A.γ k → L.mass w i = L.mass w k :=
    fun _ _ ↦ Space.mass_eq_of_equal hl.rational hw hk
  have he := Order.diagonal_limit_iff ha.2.1 (above_bound ha hb hc) hp hr hn hu j
    (Space.mass_nonzero ha.2.1 hl hw hk h₀) hi
  rw [← he,← hg]
  exact ⟨fun h ↦ h.limit hf,fun h ↦ ⟨a,hf,h⟩⟩

omit ht ha hb hc in
theorem highest_exists {γ : Weight n} (hγ : Antitone γ) {M : Space n} (hm : M.Simple (γ-box j)) :
    ∃ w ∈ M.defining.weight γ, w ≠ 0 ∧ ∀ i k, i < k → M.defining.E i k w = 0 := by
  obtain ⟨U,hu⟩ := (Space.External.pieri hm).1
  obtain ⟨i,hi⟩ := hu.2 γ ⟨hγ,j,(sub_add_cancel _ _).symm⟩
  have hs := U.simple i
  rw [hi] at hs
  obtain ⟨x,hx,h₀,hk⟩ := hs.highest
  refine ⟨(U.emb i).f x,(U.emb i).weight hx,?_,?_⟩
  · simpa using (U.emb i).injective.ne h₀
  · intro a k hak
    rw [(U.emb i).equiv,hk a k hak,map_zero]

theorem all_count_bounds (j : Fin n) (hj : BlockEnd A.γ j) :
    CountBound (A.Everywhere s) (A.initial j) s := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    obtain ⟨M,hm⟩ := Space.External.simple ((block_end_iff ha.2.1).mp hj)
    obtain ⟨w,hw,h₀,hk⟩ := highest_exists ha.2.1 hm
    apply (count_bound_iff ht ha hb hc hm hw hk h₀ ih).mpr
    intro he
    exact (he M hm.rational).preimage hm.rational hw

end Opposition
end Upq.Angular
