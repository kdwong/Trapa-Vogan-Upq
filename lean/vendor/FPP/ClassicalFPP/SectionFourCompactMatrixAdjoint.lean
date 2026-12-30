import ClassicalFPP.SectionFourCompactPointSeparation
import ClassicalFPP.SectionFourCompactPointsEquivalence
import ClassicalFPP.RationalInvariantHom

/-! The rational conjugation action constructed from the original compact
defining representation. -/

noncomputable section
open Matrix ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin r ⊕ Fin r
local notation "V" => Idx → ℂ
local notation "N" => Matrix Idx Idx ℂ
local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)

@[instance_reducible] def compactMatrixAdjoint : RationalRepresentation K N :=
  transport
    (homComodule (compactSymplecticDefiningRepresentation r)
      (compactSymplecticDefiningRepresentation r) (compactCoordinateAlgebraicPointsSeparate r))
    (LinearMap.toMatrixAlgEquiv'.symm.toLinearEquiv : N ≃ₗ[ℂ] Module.End ℂ V)

theorem compactMatrixAdjoint_atPoint (p : Points) (X : N) :
    atPoint p.ofConv (compactMatrixAdjoint r) X =
      (compactSymplecticDefiningPoints r p).val.val * X *
        (compactSymplecticDefiningPoints r p⁻¹).val.val := by
  let E := compactSymplecticDefiningRepresentation r
  let c := homComodule E E (compactCoordinateAlgebraicPointsSeparate r)
  let e : Module.End ℂ V ≃ₐ[ℂ] N := LinearMap.toMatrixAlgEquiv'
  letI := c
  letI := compactMatrixAdjoint r
  have hn := atPoint_natural p.ofConv e.symm.toLinearEquiv.toLinearMap
    (transportHom c e.symm.toLinearEquiv).map_coact X
  change atPoint p.ofConv c (e.symm X) =
    e.symm (atPoint p.ofConv (compactMatrixAdjoint r) X) at hn
  apply e.symm.injective
  rw [← hn]
  change atPoint p.ofConv c (e.symm X) =
    e.symm (e (atPoint p.ofConv E) * X * e (atPoint (p⁻¹).ofConv E))
  rw [map_mul, map_mul, e.symm_apply_apply, e.symm_apply_apply]
  apply LinearMap.ext
  intro v
  exact homComodule_atPoint E E (compactCoordinateAlgebraicPointsSeparate r) p (e.symm X) v

end ClassicalFPP.SectionFour
