import ClassicalFPP.SectionFiveQuaternionicDefiningPointBlocks
import ClassicalFPP.SectionFiveQuaternionicAdjoint

/-! The two defining blocks at algebraic points of the original compact product. -/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open Langlands.ClassicalAndExceptionalGroups Matrix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

/-- The original compact product matrix at an algebraic point is block
diagonal, with the two defining symplectic matrices as its blocks. -/
theorem quaternionicCompactProductPoints_blocks (p q : ℕ)
    (k : WithConv ((ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐ[ℂ] ℂ)) :
    let f₁ := k.ofConv.comp (productCoordinateInl
      (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)).toAlgHom
    let f₂ := k.ofConv.comp (productCoordinateInr
      (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)).toAlgHom
    (quaternionicCompactBlockCoordinates (Fin p) (Fin q))
      (quaternionicCompactProductPoints p q k).val =
    Matrix.fromBlocks
      (toSymplecticBlocks p ℂ ((quaternionicCompactUniversal p).val.map f₁)) 0 0
      (toSymplecticBlocks q ℂ ((quaternionicCompactUniversal q).val.map f₂)) := by
  intro f₁ f₂
  have hm := quaternionicCompactProductMatrix_blocks p q k.ofConv.toLinearMap
  have hp : (quaternionicCompactProductPoints p q k).val =
      (quaternionicCompactProductMatrix p q).map k.ofConv := by
    change rationalDefiningPointMatrix (quaternionicCompactProductDefining p q) k = _
    rw [rationalDefiningPointMatrix_eq,
      quaternionicCompactProductDefining_coefficients]
  rw [hp]
  change (quaternionicCompactBlockCoordinates (Fin p) (Fin q))
    ((quaternionicCompactProductMatrix p q).map k.ofConv) = _
  convert hm using 1 <;> ext i j <;> rfl

end ClassicalFPP.SectionFive
