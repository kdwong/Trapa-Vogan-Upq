import ClassicalFPP.SectionFourCompactUnitaryCoordinates
import ClassicalFPP.SectionSixUnitaryGroupTopology

/-! Standard compact unitary coordinates for an orthogonal positive factor. -/

noncomputable section
open Matrix WithConv TauCeti.GeneralLinear
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

abbrev CompactUnitaryFactorAlgebra (p q : ℕ) := SectionFour.compactFactorCoordinateAlgebra p q 1

variable (p q : ℕ)
local notation "B" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q

def compactUnitaryFactorCoordinates : UnitaryCompactCoordinates (CompactUnitaryFactorAlgebra p q) p q where
  coordinate := (SectionFour.compactFactorHopfEquiv p q 1 (by norm_num)).symm.toAlgEquiv
  comul := CoalgHomClass.map_comp_comul (SectionFour.compactFactorHopfEquiv p q 1 (by norm_num)).symm
  counit := CoalgHomClass.counit_comp (SectionFour.compactFactorHopfEquiv p q 1 (by norm_num)).symm
  points := (SectionFour.compactFactorHopfEquiv p q 1 (by norm_num)).mapDomainMulEquiv.trans
    (SectionFour.compactUnitaryProductPointsEquiv p q)
  topEvaluation := by
    intro f i j
    exact SectionFour.compactUnitaryProductPoints_top p q
      ((SectionFour.compactFactorHopfEquiv p q 1 (by norm_num)).mapDomainMulEquiv f) i j
  bottomEvaluation := by
    intro f i j
    exact SectionFour.compactUnitaryProductPoints_bottom p q
      ((SectionFour.compactFactorHopfEquiv p q 1 (by norm_num)).mapDomainMulEquiv f) i j

theorem compactUnitaryFactorCoordinates_top (i j : Fin p) :
    (compactUnitaryFactorCoordinates p q).topEntry i j =
      (SectionFour.compactFactorTopGeneralLinear p q 1 (by norm_num)).val i j := by
  have h := SectionFour.compactFactorForwardCoordinateHom_top p q 1 (by norm_num)
  exact congrArg (fun M : Matrix (Fin p) (Fin p) B ↦ M i j) h

theorem compactUnitaryFactorCoordinates_bottom (i j : Fin q) :
    (compactUnitaryFactorCoordinates p q).bottomEntry i j =
      (SectionFour.compactFactorBottomGeneralLinear p q 1 (by norm_num)).val i j := by
  have h := SectionFour.compactFactorForwardCoordinateHom_bottom p q 1 (by norm_num)
  exact congrArg (fun M : Matrix (Fin q) (Fin q) B ↦ M i j) h

def compactUnitaryFactorUniversal : Matrix.GeneralLinearGroup (Fin (p + q)) B :=
  SectionFour.compactLeviUniversalGeneralLinear (p + q) (SectionFour.compactFactorSignedLevel p q 1)

theorem compactUnitaryFactorUniversal_blocks :
    (compactUnitaryFactorUniversal p q).val = (SectionFour.compactFactorMatrixBlocks p q B).symm
      (Matrix.fromBlocks (SectionFour.compactFactorTopGeneralLinear p q 1 (by norm_num)).val 0 0
        (SectionFour.compactFactorBottomGeneralLinear p q 1 (by norm_num)).val) := by
  apply (SectionFour.compactFactorMatrixBlocks p q B).injective
  rw [(SectionFour.compactFactorMatrixBlocks p q B).apply_symm_apply]
  change (SectionFour.compactFactorUniversalBlocks p q 1).val =
    Matrix.fromBlocks
      (SectionFour.compactFactorTopGeneralLinear p q 1 (by norm_num)).val 0 0
      (SectionFour.compactFactorBottomGeneralLinear p q 1 (by norm_num)).val
  exact SectionFour.compactFactorUniversalBlocks_reassemble p q 1 (by norm_num)

theorem compactUnitaryFactorUniversal_coordinate_entries :
    (compactUnitaryFactorUniversal p q).val = (SectionFour.compactFactorMatrixBlocks p q B).symm
      (Matrix.fromBlocks (compactUnitaryFactorCoordinates p q).topEntry 0 0
        (compactUnitaryFactorCoordinates p q).bottomEntry) := by
  have ht : (compactUnitaryFactorCoordinates p q).topEntry =
      (SectionFour.compactFactorTopGeneralLinear p q 1 (by norm_num)).val := by
    ext i j; exact compactUnitaryFactorCoordinates_top p q i j
  have hb : (compactUnitaryFactorCoordinates p q).bottomEntry =
      (SectionFour.compactFactorBottomGeneralLinear p q 1 (by norm_num)).val := by
    ext i j; exact compactUnitaryFactorCoordinates_bottom p q i j
  rw [ht, hb, compactUnitaryFactorUniversal_blocks]

end ClassicalFPP.SectionSix
