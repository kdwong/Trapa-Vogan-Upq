import AlgebraicFPP.Main
import AlgebraicFPP.Normalization
import AlgebraicFPP.Coordinates

/-! Normalization on an occurring compact type and transport back to
the original Hermitian form. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
  {V : Type} [AddCommGroup V] [Module ℂ V]

variable (R : P.pairCoordinates.Presentation)
  (X : HC.{0} R.pair) (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ)

def coordinateForm (hH : HermitianOn R X H) :
    InvariantHermitianForm (P := P) R X := by
  let Y := X.obj.toJointRepresentation
  letI : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
  letI : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
  exact (invariantFormEquiv R X).symm
    ⟨H,hH.2.1⟩

theorem joint_normalization (K : CompactRealization A₀)
    (hH : HermitianOn R X H)
    (δ : CompactType A₀) (hδ : δ.Occurs (inCoordinates (P := P.pairCoordinates) R X).coaction) :
    ∃ G : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ, HermitianOn R X G ∧
      (G = H ∨ G = -H) ∧
      ∃ v ∈ δ.isotypic (inCoordinates (P := P.pairCoordinates) R X).coaction, 0 < (G v v).re := by
  let Y := X.obj.toJointRepresentation
  letI : Module ℝ Y.V := Module.restrictScalars ℝ ℂ Y.V
  letI : IsScalarTower ℝ ℂ Y.V := IsScalarTower.restrictScalars ℝ ℂ Y.V
  have hY := X.obj.isHC_iff.mp X.property
  obtain ⟨b,hb,he,hpos⟩ := normalized (coordinateForm R X H hH) K hH.2.2 δ hδ
  exact ⟨b.toForm,⟨hY,(invariantFormEquiv R X b).property,hb⟩,he,hpos⟩

theorem indefinite_of_normalized {b c : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {S : Submodule ℂ V}
    (he : c = b ∨ c = -b) (h : IndefiniteOn c S) : IndefiniteOn b S := by
  rcases he with rfl | rfl
  · exact h
  exact indefinite_neg _ _ h

end ClassicalFPP.ABPTV
