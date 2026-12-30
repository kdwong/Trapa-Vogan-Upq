import Upq.PropagateRegularity
import Upq.OppositionAdjoint

/-! # Regularity and the image on the highest weight lines -/

noncomputable section
open LinearMap
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {D : Rows} {L : Space n} {t : ℝ}

def Everywhere (A : Order n) (t : ℝ) :=
  ∀ L : Space n, L.Rational → A.Regular L t

theorem Regular.preimage (h : A.Regular L t) (hl : L.Rational)
    {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ) :
    ∃ y ∈ L.defining.weight A.γ, A.H L.defining (A.P L t y) = A.H L.defining x := by
  let W := L.defining.weight A.γ
  let f := (A.H L.defining).domRestrict W
  let g := ((A.H L.defining).comp (A.P L t)).domRestrict W
  have hk : ker g ≤ ker f := fun u hu ↦ h u.val u.property hu
  have hr : range g ≤ range f := by
    rintro y ⟨u,rfl⟩
    exact ⟨⟨A.P L t u.val,A.P_weight hl t u.property⟩,rfl⟩
  have he : range g = range f := by
    apply Submodule.eq_of_le_of_finrank_eq hr
    have h₁ := Submodule.finrank_mono hk
    have h₂ := Submodule.finrank_mono hr
    have h₃ := f.finrank_range_add_finrank_ker
    have h₄ := g.finrank_range_add_finrank_ker
    have he : Module.finrank ℂ (range f) + Module.finrank ℂ (ker f) =
        Module.finrank ℂ (range g) + Module.finrank ℂ (ker g) := h₃.trans h₄.symm
    exact Nat.le_antisymm h₂ (Nat.le_of_add_le_add_right (le_trans he.le (Nat.add_le_add_left h₁ _)))
  have hm : f ⟨x,hx⟩ ∈ range g := he.symm ▸ LinearMap.mem_range_self f _
  obtain ⟨u,hu⟩ := hm
  exact ⟨u.val,u.property,hu⟩

theorem everywhere_iff (ha : A.Presents D) :
    A.Everywhere t ↔ A.CoversHighest t := by
  constructor
  · intro h _ _ L hl _ hx _
    exact (h L hl.rational).preimage hl.rational hx
  · intro h L hl
    exact h.regular ha hl

end Upq.Angular.Order
