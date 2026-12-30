import ClassicalFPP.RationalExteriorDuality
import ClassicalFPP.TopExteriorDeterminant

noncomputable section

open WithConv TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {B W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (c : TauCeti.Comodule ℂ B W) (hB : AlgebraicPointsSeparate B)

local notation "d" => Module.finrank ℂ W

/-- If all point actions have determinant one, the dual top exterior power
has trivial rational coaction. -/
theorem topExteriorDualCoact_eq_tmul_one
    (hdet : ∀ p : B →ₐ[ℂ] ℂ, (atPoint p c).det = 1)
    (ω : Module.Dual ℂ (⋀[ℂ]^(d) W)) :
    (exteriorPowerDualComodule c hB (d)).coact ω = ω ⊗ₜ[ℂ] (1 : B) := by
  letI : FiniteDimensional ℂ (⋀[ℂ]^(d) W) :=
    Module.Finite.of_basis ((Module.finBasis ℂ W).exteriorPower (d))
  apply tensor_eq_of_algebraicPoints hB
  intro p
  rw [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  change atPoint p (exteriorPowerDualComodule c hB (d)) ω = ω
  apply LinearMap.ext
  intro x
  let r : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  let E := exteriorPowerComodule c (d)
  have he : atPoint (r⁻¹).ofConv E = LinearMap.id := by
    change atPoint (r⁻¹).ofConv (exteriorPowerComodule c (d)) = _
    rw [exteriorPower_atPoint, topExteriorMap_eq_det, hdet, one_smul]
  change atPoint r.ofConv (finiteDual E hB) ω x = ω x
  rw [finiteDual_atPoint, he]
  rfl

end ClassicalFPP.RationalComodule

