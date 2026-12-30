import ClassicalFPP.SectionFourCompactUnitaryCoordinates

noncomputable section
open Matrix WithConv TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (p q : ℕ)
local notation "Op" => coordinateHopfAlgebra ℂ p
local notation "Oq" => coordinateHopfAlgebra ℂ q
local notation "T" => Op ⊗[ℂ] Oq

private def positiveCoordinateMap : T →ₐc[ℂ] T :=
  Bialgebra.TensorProduct.map (generalLinearContragredientHopfEquiv p).toBialgHom (BialgHom.id ℂ Oq)

private theorem positiveCoordinateMap_square :
    (positiveCoordinateMap p q).comp (positiveCoordinateMap p q) = BialgHom.id ℂ T := by
  apply BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro x y
  change generalLinearContragredientHopfEquiv p (generalLinearContragredientHopfEquiv p x) ⊗ₜ[ℂ] y =
    x ⊗ₜ[ℂ] y
  rw [generalLinearContragredientHopfEquiv_involutive]

private def positiveCoordinateEquiv : T ≃ₐc[ℂ] T :=
  BialgEquiv.ofBialgHom (positiveCoordinateMap p q) (positiveCoordinateMap p q)
    (positiveCoordinateMap_square p q) (positiveCoordinateMap_square p q)

variable (a : ℝ) (ha : 0 < a)
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a

/-- The native compact coordinates retain the contragredient original
positive block and the original negative block. -/
def originalNativeCompactFactorHopfEquiv : T ≃ₐc[ℂ] B :=
  (positiveCoordinateEquiv p q).trans (compactFactorHopfEquiv p q a ha)

theorem originalNativeCompactFactorHopfEquiv_top :
    (genericMatrix ℂ p).map ((originalNativeCompactFactorHopfEquiv p q a ha).toAlgEquiv.toAlgHom.comp
      (Algebra.TensorProduct.includeLeft : Op →ₐ[ℂ] T)) =
        ((compactFactorTopGeneralLinear p q a ha)⁻¹).val.transpose := by
  let f : Op →ₐ[ℂ] B := (compactFactorForwardCoordinateHom p q a ha).comp Algebra.TensorProduct.includeLeft
  have hu : Matrix.GeneralLinearGroup.map f.toRingHom (generalLinearUniversalUnit p) =
      compactFactorTopGeneralLinear p q a ha := by
    apply Units.ext
    exact compactFactorForwardCoordinateHom_top p q a ha
  have h := compactContragredientUnit_map f.toRingHom (generalLinearUniversalUnit p)
  rw [hu] at h
  ext i j
  change compactFactorForwardCoordinateHom p q a ha
    (generalLinearContragredientHopfEquiv p (genericMatrix ℂ p i j) ⊗ₜ[ℂ] (1 : Oq)) = _
  have he := congrArg (fun M : Matrix (Fin p) (Fin p) Op ↦ M i j)
    (generalLinearContragredientCoordinateHom_matrix p)
  change generalLinearContragredientHopfEquiv p (genericMatrix ℂ p i j) =
    (compactContragredientUnit (generalLinearUniversalUnit p)).val i j at he
  rw [he]
  exact (congrArg (fun U : Matrix.GeneralLinearGroup (Fin p) B ↦ U.val i j) h).symm

theorem originalNativeCompactFactorHopfEquiv_bottom :
    (genericMatrix ℂ q).map ((originalNativeCompactFactorHopfEquiv p q a ha).toAlgEquiv.toAlgHom.comp
      (Algebra.TensorProduct.includeRight : Oq →ₐ[ℂ] T)) =
        (compactFactorBottomGeneralLinear p q a ha).val := by
  ext i j
  change compactFactorForwardCoordinateHom p q a ha
    (generalLinearContragredientHopfEquiv p 1 ⊗ₜ[ℂ] genericMatrix ℂ q i j) = _
  rw [map_one]
  exact congrArg (fun M : Matrix (Fin q) (Fin q) B ↦ M i j)
    (compactFactorForwardCoordinateHom_bottom p q a ha)

def originalNativeUnitaryCompactCoordinates :
    UnitaryCompactCoordinates (compactFactorCoordinateAlgebra p q a) p q where
  coordinate := (originalNativeCompactFactorHopfEquiv p q a ha).symm.toAlgEquiv
  comul := CoalgHomClass.map_comp_comul (originalNativeCompactFactorHopfEquiv p q a ha).symm
  counit := CoalgHomClass.counit_comp (originalNativeCompactFactorHopfEquiv p q a ha).symm
  points := (originalNativeCompactFactorHopfEquiv p q a ha).mapDomainMulEquiv.trans
    (compactUnitaryProductPointsEquiv p q)
  topEvaluation := by
    intro f i j
    exact compactUnitaryProductPoints_top p q
      ((originalNativeCompactFactorHopfEquiv p q a ha).mapDomainMulEquiv f) i j
  bottomEvaluation := by
    intro f i j
    exact compactUnitaryProductPoints_bottom p q
      ((originalNativeCompactFactorHopfEquiv p q a ha).mapDomainMulEquiv f) i j

theorem originalNativeUnitaryCompactCoordinates_top (i j : Fin p) :
    (originalNativeUnitaryCompactCoordinates p q a ha).topEntry i j =
      ((compactFactorTopGeneralLinear p q a ha)⁻¹).val.transpose i j :=
  congrFun (congrFun (originalNativeCompactFactorHopfEquiv_top p q a ha) i) j

theorem originalNativeUnitaryCompactCoordinates_bottom (i j : Fin q) :
    (originalNativeUnitaryCompactCoordinates p q a ha).bottomEntry i j =
      (compactFactorBottomGeneralLinear p q a ha).val i j :=
  congrFun (congrFun (originalNativeCompactFactorHopfEquiv_bottom p q a ha) i) j

end ClassicalFPP.SectionFour
