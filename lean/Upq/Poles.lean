import Upq.Lemma72
import Upq.Presentations

/-! # The criterion for regularity above a lattice point -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Opposition

theorem poles {mixed} : (signs mixed).Poles := by
  intro D b t ht hb hc
  constructor
  · intro hr L R h hcut s hs
    obtain ⟨A,ha⟩ := presentation D
    have hts : (t:ℝ) < s := by exact_mod_cast hs
    have he : A.Everywhere s := fun M hm ↦ hr A ha M hm _ hts
    exact (regular_cut_iff ht ha hb (s := s) (by omega)).mp he L R h hcut
  · intro hf n A ha M hm z hz
    by_contra h
    obtain ⟨x,_,he⟩ := Order.endpoint_of_singular ha hm h
    obtain ⟨s,rfl⟩ : ∃ s : ℤ, z = (s:ℝ) :=
      he.elim (fun hu ↦ ⟨_,hu⟩) (fun hv ↦ ⟨_,hv⟩)
    have hs : t < s := by exact_mod_cast hz
    apply h
    exact (regular_cut_iff ht ha hb (s := s) (by omega)).mpr
      (fun L R hd hcut ↦ hf _ _ hd hcut s hs) M hm

end Opposition
end Upq.Angular
