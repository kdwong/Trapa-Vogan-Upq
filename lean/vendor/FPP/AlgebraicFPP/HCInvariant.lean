import AlgebraicFPP.HCForms
import SharedGK.HermitianForms.Hermitian

/-! Invariance at the real compact points of an algebraic Harish–Chandra object. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra WithConv
open scoped TensorProduct
namespace ClassicalFPP.ABPTV
set_option autoImplicit false
set_option maxHeartbeats 400000
universe u
variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation) (X : HC.{u} R.pair)

/-- The invariant, nondegenerate Hermitian form condition of ABPTV, on the
underlying complex vector space of the given Harish–Chandra module. -/
abbrev HermitianOn (H : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ) : Prop :=
  letI : Module ℝ X.obj.V := Module.restrictScalars ℝ ℂ X.obj.V
  letI : IsScalarTower ℝ ℂ X.obj.V := IsScalarTower.restrictScalars ℝ ℂ X.obj.V
  IsHermitianHarishChandraModule R.pair (realInclusion (P := P) R)
    X.obj.compactAction X.obj.lieAction H

/-- Evaluation at a real point gives the action of its image in the complex group. -/
theorem actAtRealPoint_eq (k : WithConv (A₀ →ₐ[ℝ] ℝ)) (v : X.obj.V) :
    actAtRealPoint R X k.ofConv v = X.obj.compactAction (realInclusion (P := P) R k) v := by
  rw [← inCoordinates_compact (P := P.pairCoordinates) R X, R.action_apply, point_realInclusion]
  rfl

variable [Module ℝ X.obj.V] [IsScalarTower ℝ ℂ X.obj.V]

/-- The same sesquilinear form satisfies the two descriptions of invariance. -/
def invariantFormEquiv :
    InvariantHermitianForm R X ≃
      {b : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ //
        IsInvariantHermitianForm (X.obj.compactAction.comp (realInclusion (P := P) R))
          (realLieAction X.obj.lieAction) b} := by
  refine Equiv.subtypeEquivRight fun b ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h k v w
    change b (X.obj.compactAction (realInclusion (P := P) R k) v)
      (X.obj.compactAction (realInclusion (P := P) R k) w) = _
    rw [← actAtRealPoint_eq R X, ← actAtRealPoint_eq R X]
    exact h k.ofConv v w
  · intro h k v w
    have e := actAtRealPoint_eq R X (toConv k)
    exact (congrArg₂ (fun x y : X.obj.V ↦ b x y) (e v) (e w)).trans (h (toConv k) v w)

end ClassicalFPP.ABPTV
