import ClassicalFPP.InflatedKernelMembership
import ClassicalFPP.InflatedKernel
import ClassicalFPP.SectionFourOriginalRotationPair

noncomputable section
open Matrix LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open ClassicalFPP.SectionSix
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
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

theorem originalRotationEigenHom_intertwines (z : ℂ) :
    Representations.restrictionIntertwines
    (P := originalRotationLeviPair r c hB) (Q := originalCompactLeviAmbientPair r c)
    (originalRotationLeviLie r c).incl rfl (originalRotationLeviPair_adjoint r c hB)
    (originalCompactLeviDefiningGKModule r c)
    (originalRotationEigenHom r c hB z).toLinearMap :=
  Representations.restriction_eigen
    (P := originalRotationLeviPair r c hB) (Q := originalCompactLeviAmbientPair r c)
    (originalRotationLeviLie r c).incl rfl (originalRotationLeviPair_adjoint r c hB)
    (originalCompactLeviDefiningGKModule r c) (originalCompactRotation r c)
    (fun Z ↦ Z.property) z (originalRotationEigenHom r c hB z) rfl

def originalRotationEigenspace (z : ℂ) : (Y₀).StableSubmodule :=
  Representations.inflatedKernel
    (P := originalRotationLeviPair r c hB) (Q := originalCompactLeviAmbientPair r c)
    (originalRotationLeviLie r c).incl rfl (originalRotationLeviPair_adjoint r c hB)
    (originalCompactLeviDefiningGKModule r c)
    (originalRotationEigenHom r c hB z).toLinearMap
    (originalRotationEigenHom_intertwines r c hB z)

theorem mem_originalRotationEigenspace (z : ℂ) :
    Representations.IsRestrictedEigenspace
    (P := originalRotationLeviPair r c hB) (Q := originalCompactLeviAmbientPair r c)
    (originalRotationLeviLie r c).incl rfl (originalRotationLeviPair_adjoint r c hB)
    (originalCompactLeviDefiningGKModule r c)
    (originalRotationEigenHom r c hB z).toLinearMap
    (originalRotationEigenHom_intertwines r c hB z)
    (originalCompactRotation r c) z :=
  Representations.isRestrictedEigenspace_of_sub
    (P := originalRotationLeviPair r c hB) (Q := originalCompactLeviAmbientPair r c)
    (originalRotationLeviLie r c).incl rfl (originalRotationLeviPair_adjoint r c hB)
    (originalCompactLeviDefiningGKModule r c)
    (originalRotationEigenHom r c hB z).toLinearMap
    (originalRotationEigenHom_intertwines r c hB z)
    (originalCompactRotation r c) z rfl

/-- The original positive eigenspace, with both original compatible actions. -/
abbrev originalRotationEigenspaceModule (z : ℂ) : Representations (originalRotationLeviPair r c hB) :=
  (originalRotationEigenspace r c hB z).asGK

def originalPositiveFactorDefiningModule (p q : ℕ) (a : ℝ) (ha : 0 < a) :=
  originalRotationEigenspaceModule (p + q) (compactFactorSignedLevel p q a)
    (compactFactorAlgebraicPointsSeparate p q a ha) ((a : ℂ) * Complex.I)

end ClassicalFPP.SectionFour
