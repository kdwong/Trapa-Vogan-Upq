import AlgebraicFPP.UnitaryCompactConnected
import ClassicalFPP.RightCohomologicalSubquotientCharacter
import SharedGK.Modules.Structure

/-! Fixedness of the entire enveloping center for unitary block data. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)

include C in
theorem center_fixed (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
    (EnvelopingCoaction.comodule P.adjoint R.preservesBracket).coact z.val =
      z.val ⊗ₜ[ℂ] (1 : ℂ ⊗[ℝ] A) := by
  letI : FiniteDimensional ℂ g := Module.Finite.of_injective C.lie.toLinearMap C.lie.injective
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap R.injective
  apply coaction_eq_tmul_one_of_tangent_zero R.separates
    (CompactFactor.unitary_connected C.compact R.separates)
  intro D
  have h := EnvelopingCoaction.differential_adjoint P.adjoint R.preservesBracket
    D (P.inclusion D) (R.adjoint_differential D) z.val
  change LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A) D)
    ((EnvelopingCoaction.comodule P.adjoint R.preservesBracket).coact z.val) = _ at h
  rw [h,Subalgebra.mem_center_iff.mp z.property (UniversalEnvelopingAlgebra.ι ℂ (P.inclusion D)),
    sub_self]

end ClassicalFPP.UnitaryMatrixCoordinates
