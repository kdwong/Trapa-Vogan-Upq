import SharedGK.Modules.Basic
import ClassicalFPP.RationalTangent
import Mathlib.Algebra.DualNumber

/-! Identity tangents as algebraic points with values in the dual numbers. -/

noncomputable section
open Langlands.LinearAlgebraicGroups

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {B : Type*} [CommRing B] [Bialgebra ℂ B]

def tangentDualNumberPoint (Z : AlgebraicGroupLieAlgebra ℂ B) : B →ₐ[ℂ] DualNumber ℂ where
  toFun b := ((Bialgebra.counitAlgHom ℂ B) b, tangentFunctional B Z b)
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp [tangentFunctional]
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp [tangentFunctional]
  map_add' a b := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul (Bialgebra.counitAlgHom ℂ B) a b
    · change tangentFunctional B Z (a * b) =
        (Bialgebra.counitAlgHom ℂ B) a * tangentFunctional B Z b +
          tangentFunctional B Z a * (Bialgebra.counitAlgHom ℂ B) b
      simpa only [Bialgebra.counitAlgHom_apply, add_comm] using tangentFunctional_mul Z a b
  commutes' z := by
    apply TrivSqZeroExt.ext
    · exact (Bialgebra.counitAlgHom ℂ B).commutes z
    · change tangentFunctional B Z (algebraMap ℂ B z) = 0
      simp [tangentFunctional]

theorem tangentDualNumberPoint_snd (Z : AlgebraicGroupLieAlgebra ℂ B) (b : B) :
    (tangentDualNumberPoint Z b).snd = tangentFunctional B Z b := rfl

theorem algebraicTangent_ext {Z W : AlgebraicGroupLieAlgebra ℂ B}
    (h : ∀ b, tangentFunctional B Z b = tangentFunctional B W b) : Z = W := by
  letI : Algebra B ℂ := counitAlgebra ℂ B
  apply (identityDerivationEquivLeftInvariant ℂ B).symm.injective
  ext b
  exact h b

end ClassicalFPP.SectionFour
