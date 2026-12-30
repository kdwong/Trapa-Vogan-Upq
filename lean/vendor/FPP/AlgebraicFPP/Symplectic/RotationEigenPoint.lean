import AlgebraicFPP.Symplectic.RestrictedPoints
import ClassicalFPP.SectionFourOriginalRotationModule

/-! The compact action on a rotation eigenspace. -/

noncomputable section
open Matrix LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ) (c : Fin r → ℝ)
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "B" => ℂ ⊗[ℝ] L
local notation "Idx" => Fin r ⊕ Fin r
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "V" => (originalCompactLeviDefiningGKModule r c).V
local notation "X₀" => originalCompactLeviDefiningGKModule r c

local instance : IsKilling ℝ spR := Langlands.RealCoveringGroups.isKilling_sp
local instance : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
local instance : Module.Flat ℂ B := Module.Flat.of_free
local instance : TauCeti.Comodule ℂ B (X₀).V := (X₀).coaction

variable (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c))
local notation "Y₀" => originalRotationLeviDefiningModule r c hB

theorem originalRotationEigenspace_point (z : ℂ) :
    Representations.RestrictedKernelPoints
    (P := originalRotationLeviPair r c hB) (Q := originalCompactLeviAmbientPair r c)
    (originalRotationLeviLie r c).incl rfl (originalRotationLeviPair_adjoint r c hB)
    (originalCompactLeviDefiningGKModule r c)
    (originalRotationEigenHom r c hB z).toLinearMap
    (originalRotationEigenHom_intertwines r c hB z) :=
  Representations.restrictedKernelPoints
    (P := originalRotationLeviPair r c hB) (Q := originalCompactLeviAmbientPair r c)
    (originalRotationLeviLie r c).incl rfl (originalRotationLeviPair_adjoint r c hB)
    (originalCompactLeviDefiningGKModule r c)
    (originalRotationEigenHom r c hB z).toLinearMap
    (originalRotationEigenHom_intertwines r c hB z)

end ClassicalFPP.SectionFour
