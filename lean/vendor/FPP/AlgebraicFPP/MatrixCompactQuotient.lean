import AlgebraicFPP.Symplectic.UnitaryCoordinateChange
import ClassicalFPP.BlockTangentComplement
import SharedGK.Modules.Basic

/-! The compact homomorphism defined by two rational representations, including a block of dimension zero. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule TauCeti.GeneralLinear Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  {p q : ℕ} {U V : Type} [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  (C : UnitaryCompactCoordinates A p q)
  (b : Module.Basis (Fin p) ℂ U) (c : Module.Basis (Fin q) ℂ V)
local notation "B₀" => ℂ ⊗[ℝ] A

def matrixQuotient : (B₀) →ₐc[ℂ] B :=
  (Bialgebra.mulBialgHom ℂ B).comp
    ((Bialgebra.TensorProduct.map (coordinateBialgHom (H := B) b)
      (coordinateBialgHom (H := B) c)).comp C.coordinateHopf.toBialgHom)

theorem matrixQuotient_entry (x : coordinateHopfAlgebra ℂ p) (y : coordinateHopfAlgebra ℂ q) :
    matrixQuotient (B := B) C b c (C.coordinate.symm (x ⊗ₜ[ℂ] y)) =
      coordinateBialgHom (H := B) b x * coordinateBialgHom (H := B) c y := by
  change (Bialgebra.mulBialgHom ℂ B)
    (Bialgebra.TensorProduct.map (coordinateBialgHom (H := B) b)
      (coordinateBialgHom (H := B) c) (C.coordinate (C.coordinate.symm (x ⊗ₜ[ℂ] y)))) = _
  rw [AlgEquiv.apply_symm_apply,Bialgebra.TensorProduct.map_tmul]
  rfl

theorem matrixQuotient_top (i j : Fin p) :
    matrixQuotient (B := B) C b c (C.topEntry i j) = coefficientMatrix (C := B) b i j := by
  unfold UnitaryCompactCoordinates.topEntry
  rw [matrixQuotient_entry,map_one,mul_one,genericMatrix_apply,coordinateBialgHom_X]

theorem matrixQuotient_bottom (i j : Fin q) :
    matrixQuotient (B := B) C b c (C.bottomEntry i j) = coefficientMatrix (C := B) c i j := by
  unfold UnitaryCompactCoordinates.bottomEntry
  rw [matrixQuotient_entry,map_one,one_mul,genericMatrix_apply,coordinateBialgHom_X]

theorem matrixQuotient_tangent {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
    {F : UnitarySignatureContext P p q} (D : UnitaryMatrixCoordinates F)
    (t : AlgebraicGroupLieAlgebra ℂ B) :
    D.lie (P.inclusion (coordinateTangentMap (matrixQuotient D.compact b c) t)) =
      unitaryBlockDiagonal (LinearMap.toMatrix b b (lieAction (B := B) U t))
        (LinearMap.toMatrix c c (lieAction (B := B) V t)) := by
  rw [D.inclusion,coordinateTangentMap_functional]
  congr 1
  · ext i j
    rw [LinearMap.comp_apply,toMatrix_lieAction,← matrixQuotient_top (B := B) D.compact b c]
    rfl
  · ext i j
    rw [LinearMap.comp_apply,toMatrix_lieAction,← matrixQuotient_bottom (B := B) D.compact b c]
    rfl

end ClassicalFPP.CompactFactor
