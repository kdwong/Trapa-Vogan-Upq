import SharedGK.HeckeAlgebras.PairRestrictionData
import ClassicalFPP.ParabolicEnvelopingAction

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

/-- The compact Levi restriction for a theta-stable parabolic is a compact pair restriction. -/
def compactPairRestriction : GKCoordinates.CompactRestriction P.pairCoordinates Q.ambientPair where
  coordinate := Q.restriction
  tangent := Q.compactInclusion
  inclusion_eq := Q.ambient_inclusion
  tangent_eq Y := (Q.compact_differential Y).symm
  adjoint_eq := by
    rw [Q.ambient_adjoint]
    rfl

end ClassicalFPP.ProperThetaStableParabolic
