import Upq.FixedPrefix

/-! # Extending a first test across unchanged final coordinates -/

noncomputable section
open Multiset
namespace Upq.Angular.Opposition
variable {n : ℕ} {D R : Rows} {A : Order n} {L : Space n}

theorem fixed_suffix (hc : Cut D R) (ht : tests D) (ha : A.Presents (D+R))
    {i j : Fin n} (hij : i < j) (hj : ∀ y ∈ R, y.γ < A.γ j)
    (hl : L.Simple (A.γ + box i - box j)) : A.Nonnegative L := by
  have ha' := ha.reflect
  rw [dual_add,add_comm] at ha'
  have he : opposite (A.γ + box i - box j) =
      A.reflected.γ + box j.rev - box i.rev := by
    rw [Order.γ_reflected]
    funext k
    have hi : k.rev = i ↔ k = i.rev := Fin.rev_involutive.eq_iff
    have hj' : k.rev = j ↔ k = j.rev := Fin.rev_involutive.eq_iff
    simp only [opposite,Pi.sub_apply,Pi.add_apply,box,hi,hj']
    omega
  have hr := hl.reflect
  rw [he] at hr
  have hi (y) (hy : y ∈ dual R) : A.reflected.γ j.rev < y.γ := by
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
    rw [Order.γ_reflected,opposite,Fin.rev_rev]
    have h := hj u hu
    simp only [Row.γ,Row.dual] at h ⊢
    omega
  have hp := fixed_prefix hc.dual ((dual_tests D).mpr ht) ha'
    (Fin.rev_lt_rev.mpr hij) hi hr
  intro v hv
  have hv' : v ∈ L.reflected.weight A.reflected.γ := by
    rw [Order.γ_reflected]
    exact L.reflected_weight hv
  have h := hp v hv'
  rwa [A.opposite_H L hl.rational v hv] at h

end Upq.Angular.Opposition
