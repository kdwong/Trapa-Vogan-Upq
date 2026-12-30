import AlgebraicFPP.UnitaryCompactCoordinates
import AlgebraicFPP.BlockMatrixQuotient

/-! Existence of the algebraic compact block subgroup with precisely the prescribed ideal. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
  {d : UnitaryBlockDatum p q}
local notation "M" => UnitaryMatrixLie p q
local notation "A₁" => (ℂ ⊗[ℝ] A)

open private ClassicalFPP.SectionSix.unitaryCompactBlockMatrix_mul
  from ClassicalFPP.SectionSixBorelCompactCharacter

theorem compactMatrix_one :
    C.compactCoordinateMatrix.map (Bialgebra.counitAlgHom ℂ A₁) = 1 := by
  change C.compactCoordinateMatrix.map (1 : WithConv (A₁ →ₐ[ℂ] ℂ)).ofConv = _
  rw [unitaryCompactCoordinateMatrix_eval]
  simp [unitaryBlockDiagonal]

theorem compactMatrix_mul (x y : WithConv (A₁ →ₐ[ℂ] ℂ)) :
    C.compactCoordinateMatrix.map (x*y).ofConv =
      C.compactCoordinateMatrix.map x.ofConv * C.compactCoordinateMatrix.map y.ofConv := by
  simp only [unitaryCompactCoordinateMatrix_eval,toConv_ofConv,map_mul,
    Prod.fst_mul,Prod.snd_mul,Units.val_mul]
  exact (ClassicalFPP.SectionSix.unitaryCompactBlockMatrix_mul _ _ _ _).symm

theorem exists_block_quotient (d : UnitaryBlockDatum p q) :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B), Function.Surjective r ∧
        RingHom.ker r.toAlgHom.toRingHom = C.blockCompactIdeal d :=
  exists_block_matrix_quotient R.separates C.compactCoordinateMatrix
    C.compactMatrix_one C.compactMatrix_mul d.coordinateBlock

end UnitaryMatrixCoordinates

end ClassicalFPP
