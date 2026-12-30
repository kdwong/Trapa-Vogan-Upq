import ClassicalFPP.SectionFourSymplecticRealCompactCoordinates

/-! The original algebraic compact tangent in the conjugate phase
coordinates, including both original noncompact differential actions. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]
local notation "M" => Matrix I I ℂ

/-- The complex-linear infinitesimal change from the Cayley compact
coordinates to the conjugate defining representation. -/
def symplecticPhaseMatrixLieEquiv : M ≃ₗ⁅ℂ⁆ M :=
  LieEquiv.ofBijective negativeTransposeLieHom
    (show Function.Involutive (negativeTransposeLieHom (I := I)) from
      fun A ↦ by simp [negativeTransposeLieHom]).bijective

theorem symplecticPhaseMatrixLieEquiv_apply (A : M) :
    symplecticPhaseMatrixLieEquiv A = -A.transpose := rfl

theorem symplecticPhaseMatrixLieEquiv_diagonal (a : I → ℂ) :
    symplecticPhaseMatrixLieEquiv (Matrix.diagonal a) = Matrix.diagonal (-a) := by
  simp [symplecticPhaseMatrixLieEquiv_apply]

theorem symplecticPhaseMatrixLieEquiv_root (i j : I) :
    symplecticPhaseMatrixLieEquiv (Matrix.single i j (1 : ℂ)) =
      -Matrix.single j i (1 : ℂ) := by
  simp [symplecticPhaseMatrixLieEquiv_apply, Matrix.transpose_single]

theorem symmetricMatrixAction_phase (A : M) (B : symmetricMatrices I) :
    symmetricMatrixAction A B =
      dualSymmetricMatrixAction (symplecticPhaseMatrixLieEquiv A) B := by
  apply Subtype.ext
  simp [dualSymmetricMatrixAction_val, symmetricMatrixAction_val,
    symplecticPhaseMatrixLieEquiv_apply, Matrix.neg_mul, Matrix.mul_neg, add_comm]

theorem dualSymmetricMatrixAction_phase (A : M) (B : symmetricMatrices I) :
    dualSymmetricMatrixAction A B =
      symmetricMatrixAction (symplecticPhaseMatrixLieEquiv A) B := by
  apply Subtype.ext
  simp [dualSymmetricMatrixAction_val, symmetricMatrixAction_val,
    symplecticPhaseMatrixLieEquiv_apply, Matrix.neg_mul, Matrix.mul_neg, add_comm]

section OriginalCartan

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀}

local notation "Coord" => ℂ ⊗[ℝ] A₀

variable (c : (ℂ ⊗[ℝ] g₀) ≃ₗ⁅ℂ⁆ ↥(LieAlgebra.Symplectic.sp I ℂ))
variable (hθ : ∀ X : ℂ ⊗[ℝ] g₀,
  (c (complexificationLieEquiv P.theta X)).val = -(c X).val.transpose)

/-- The original algebraic compact tangent with the sign and transpose
of the conjugate compact defining representation. -/
def symplecticAlgebraicCompactPhaseLieEquiv :
    AlgebraicGroupLieAlgebra ℂ Coord ≃ₗ⁅ℂ⁆ M :=
  (symplecticAlgebraicCompactLieEquiv c hθ).trans symplecticPhaseMatrixLieEquiv

theorem symplecticAlgebraicCompactPhaseLieEquiv_apply
    (Z : AlgebraicGroupLieAlgebra ℂ Coord) :
    symplecticAlgebraicCompactPhaseLieEquiv c hθ Z =
      -(symplecticAlgebraicCompactLieEquiv c hθ Z).transpose := rfl

/-- The original upper noncompact differential is the dual symmetric
square in the conjugate compact coordinates. -/
theorem symplecticOriginalUpper_phase_differential
    (Z : AlgebraicGroupLieAlgebra ℂ Coord) (B : symmetricMatrices I) :
    letI := P.adjoint
    symplecticCartanLieCoordinates c
      (coactComponent (tangentFunctional Coord Z)
        ((symplecticCartanLieCoordinates c).symm (symplecticUpper B))) =
      symplecticUpper
        (dualSymmetricMatrixAction (symplecticAlgebraicCompactPhaseLieEquiv c hθ Z) B) := by
  rw [symplecticOriginalUpper_differential c hθ, symmetricMatrixAction_phase]
  rfl

/-- The original lower noncompact differential is the symmetric square
in the conjugate compact coordinates. -/
theorem symplecticOriginalLower_phase_differential
    (Z : AlgebraicGroupLieAlgebra ℂ Coord) (B : symmetricMatrices I) :
    letI := P.adjoint
    symplecticCartanLieCoordinates c
      (coactComponent (tangentFunctional Coord Z)
        ((symplecticCartanLieCoordinates c).symm (symplecticLower B))) =
      symplecticLower
        (symmetricMatrixAction (symplecticAlgebraicCompactPhaseLieEquiv c hθ Z) B) := by
  rw [symplecticOriginalLower_differential c hθ, dualSymmetricMatrixAction_phase]
  rfl

end OriginalCartan
end ClassicalFPP.SectionFour
