import SharedGK.Subquotients.Multiplicities
import ClassicalFPP.RationalFirstLevel

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.CompactType

variable {A₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup V] [Module ℂ V] (τ : CompactType A₀) (ρ : RationalRepresentation A₀ V)

/-- Evaluation on a compact type has image equal to the full isotypic space. -/
theorem evaluation_range :
    letI := τ.action
    letI := ρ
    LinearMap.range
      (RationalComodule.evaluation (A := ℂ ⊗[ℝ] A₀) (U := Fin τ.dim → ℂ) (V := V)) =
      τ.isotypic ρ := by
  let _ := τ.action
  let _ := ρ
  exact RationalComodule.range_evaluation

end ClassicalFPP.CompactType
