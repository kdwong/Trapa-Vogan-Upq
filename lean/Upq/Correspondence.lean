import Upq.RealizationKernel

/-! # Multiplicity spaces on the irreducible quotient -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular.Order.Realization
variable {n : ℕ} {A : Order n} {L : Space n} (F : A.Realization)

abbrev E := F.G.units F.Y.Y

/-- The multiplicity map of a weight vector. Its value is unchanged
upon adding an element of the radical. -/
def Represents (L : Space n) (S : L.V →ₗ[ℂ] F.Y.Y.V) (x : L.V) :=
  ∃ R, F.C.Represents (L := L) R x ∧ F.Y.map.comp R = S

theorem of_vector (hl : L.Rational) {x : L.V} (hx : x ∈ L.weight A.γ) :
    ∃ S, F.Represents L S x := by
  obtain ⟨R,hr⟩ := F.reciprocity.lift L hl x hx
  exact ⟨_,R,hr,rfl⟩

theorem of_map (hl : L.Rational) {S : L.V →ₗ[ℂ] F.Y.Y.V} (hs : LowerMap L F.E S) :
    ∃ x, F.Represents L S x := by
  obtain ⟨R,hr,he⟩ := F.Y.lift_map hs
  obtain ⟨x,hx⟩ := F.reciprocity.riesz L hl R hr
  exact ⟨x,R,hx,he⟩

variable {F} {S R : L.V →ₗ[ℂ] F.Y.Y.V} {x y : L.V}

theorem Represents.weight (hs : F.Represents L S x) : x ∈ L.weight A.γ := by
  obtain ⟨_,hr,_⟩ := hs
  exact hr.2.1

theorem Represents.lower (hs : F.Represents L S x) : LowerMap L F.E S := by
  obtain ⟨_,hr,rfl⟩ := hs
  exact hr.1.comp F.Y.intertwines

theorem Represents.vanish (hs : F.Represents L S x) (hl : L.Rational) :
    A.H L x = 0 ↔ S = 0 := by
  obtain ⟨_,hr,rfl⟩ := hs
  exact F.radical hl hr

theorem Represents.trace (hs : F.Represents L S x) (hr : F.Represents L R y) (hl : L.Rational) :
    tracePair L F.H.toForm S R = ⟪A.H L y,x⟫_ℂ := by
  obtain ⟨_,hu,rfl⟩ := hs
  obtain ⟨_,hv,rfl⟩ := hr
  rw [Order.H,Order.operator_eq,← F.onWeights.trace F.reciprocity hl hu hv]
  simp only [tracePair_apply,F.comparison,LinearMap.comp_apply]

end Upq.Angular.Order.Realization
