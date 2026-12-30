import SharedGK.Modules.Basic
import ClassicalFPP.CompactMultiplicity

noncomputable section

open WithConv
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B U V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {K : Type*} [Group K] (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)

include hε in
/-- Full isotypic evaluation has the same image before and after restriction to separating points. -/
theorem restriction_isotypic (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V) :
    letI := c
    letI := d
    ClassicalFPP.isotypic ((pointRepresentation c).comp ε) ((pointRepresentation d).comp ε) =
      LinearMap.range (evaluation (A := B) (U := U) (V := V)) := by
  let := c
  let := d
  let E := TensorProduct.congr (restrictionHomEquiv ε hε c d) (LinearEquiv.refl ℂ U)
  have he : (Langlands.RealCoveringGroups.multiplicityEvaluation
      ((pointRepresentation c).comp ε) ((pointRepresentation d).comp ε)).comp E.toLinearMap =
      evaluation := by
    apply TensorProduct.ext'
    intro f u
    rfl
  change LinearMap.range _ = LinearMap.range _
  rw [← he, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

end ClassicalFPP.RationalComodule
