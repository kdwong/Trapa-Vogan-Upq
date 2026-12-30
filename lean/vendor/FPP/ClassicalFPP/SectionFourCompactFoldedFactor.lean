import ClassicalFPP.SectionFourCompactContragredient

noncomputable section
open Matrix TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (p q : ℕ)
local notation "Op" => coordinateHopfAlgebra ℂ p
local notation "Oq" => coordinateHopfAlgebra ℂ q
local notation "T" => Op ⊗[ℂ] Oq

def compactFactorNegativeCoordinateMap : T →ₐc[ℂ] T :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ Op) (generalLinearContragredientHopfEquiv q).toBialgHom

theorem compactFactorNegativeCoordinateMap_square :
    (compactFactorNegativeCoordinateMap p q).comp (compactFactorNegativeCoordinateMap p q) =
      BialgHom.id ℂ T := by
  apply BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro x y
  change x ⊗ₜ[ℂ] generalLinearContragredientHopfEquiv q (generalLinearContragredientHopfEquiv q y) =
    x ⊗ₜ[ℂ] y
  rw [generalLinearContragredientHopfEquiv_involutive]

def compactFactorNegativeCoordinateEquiv : T ≃ₐc[ℂ] T :=
  BialgEquiv.ofBialgHom (compactFactorNegativeCoordinateMap p q) (compactFactorNegativeCoordinateMap p q)
    (compactFactorNegativeCoordinateMap_square p q) (compactFactorNegativeCoordinateMap_square p q)

variable (a : ℝ) (ha : 0 < a)
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a

/-- The original compact coordinate isomorphism in folded coordinates:
the negative axes carry the contragredient representation. -/
def compactFoldedFactorHopfEquiv : T ≃ₐc[ℂ] B :=
  (compactFactorNegativeCoordinateEquiv p q).trans (compactFactorHopfEquiv p q a ha)

theorem compactFoldedFactorHopfEquiv_top :
    (genericMatrix ℂ p).map ((compactFoldedFactorHopfEquiv p q a ha).toAlgEquiv.toAlgHom.comp
      (Algebra.TensorProduct.includeLeft : Op →ₐ[ℂ] T)) =
        (compactFactorTopGeneralLinear p q a ha).val := by
  ext i j
  change compactFactorForwardCoordinateHom p q a ha
    (genericMatrix ℂ p i j ⊗ₜ[ℂ] generalLinearContragredientHopfEquiv q 1) = _
  rw [map_one]
  exact congrArg (fun M : Matrix (Fin p) (Fin p) B ↦ M i j)
    (compactFactorForwardCoordinateHom_top p q a ha)

theorem compactFoldedFactorHopfEquiv_bottom :
    (genericMatrix ℂ q).map ((compactFoldedFactorHopfEquiv p q a ha).toAlgEquiv.toAlgHom.comp
      (Algebra.TensorProduct.includeRight : Oq →ₐ[ℂ] T)) =
        ((compactFactorBottomGeneralLinear p q a ha)⁻¹).val.transpose := by
  let b : Oq →ₐ[ℂ] B := (compactFactorForwardCoordinateHom p q a ha).comp Algebra.TensorProduct.includeRight
  have hu : Matrix.GeneralLinearGroup.map b.toRingHom (generalLinearUniversalUnit q) =
      compactFactorBottomGeneralLinear p q a ha := by
    apply Units.ext
    exact compactFactorForwardCoordinateHom_bottom p q a ha
  have h := compactContragredientUnit_map b.toRingHom (generalLinearUniversalUnit q)
  rw [hu] at h
  ext i j
  change compactFactorForwardCoordinateHom p q a ha
    ((1 : Op) ⊗ₜ[ℂ] generalLinearContragredientHopfEquiv q (genericMatrix ℂ q i j)) = _
  have he := congrArg (fun M : Matrix (Fin q) (Fin q) Oq ↦ M i j)
    (generalLinearContragredientCoordinateHom_matrix q)
  change generalLinearContragredientHopfEquiv q (genericMatrix ℂ q i j) =
    (compactContragredientUnit (generalLinearUniversalUnit q)).val i j at he
  rw [he]
  exact (congrArg (fun U : Matrix.GeneralLinearGroup (Fin q) B ↦ U.val i j) h).symm

end ClassicalFPP.SectionFour
