import ClassicalFPP.SectionFourOriginalCompactTypes
import ClassicalFPP.SectionFourPieriCompact

/-! The differential of the original rational tensor representation,
with the native compact matrix conventions retained. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local notation "A" => ℂ ⊗[ℝ] A₀

/-- The original rational tensor coaction differentiates to the sum of
the two native matrix actions on the two tensor factors. -/
theorem originalCompactPieriTensor_matrixAction
    (δ : CompactType A₀) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (d : RationalRepresentation A₀ W) :
    originalCompactMatrixAction (n + 1) (compactPieriTensorCoaction δ d) =
      matrixTensorLieHom (originalCompactMatrixAction (n + 1) δ.action)
        (originalCompactMatrixAction (n + 1) d) := by
  letI := δ.action
  letI := d
  letI := compactPieriTensorCoaction δ d
  apply LieHom.ext
  intro Y
  apply TensorProduct.ext'
  intro u w
  rw [matrixTensorLieHom_apply]
  let t := originalCompactTangentEquiv (n + 1)
    ((originalNativeCompactLieEquiv (n + 1)).symm Y)
  change TauCeti.Comodule.coactComponent (tangentFunctional A t) (u ⊗ₜ[ℂ] w) =
    matrixTensorOperator (originalCompactMatrixAction (n + 1) δ.action)
      (originalCompactMatrixAction (n + 1) d) Y (u ⊗ₜ[ℂ] w)
  rw [differential_tensor]
  rfl

end ClassicalFPP.SectionFour
