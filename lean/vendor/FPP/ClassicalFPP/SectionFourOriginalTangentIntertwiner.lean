import ClassicalFPP.SectionFourOriginalTensorDifferential
import ClassicalFPP.SectionFourOriginalCompactConnected
import ClassicalFPP.CartanPairConnectedIntertwiners

/-! Native matrix intertwining and stability are exactly their original
algebraic compact tangent counterparts. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 400000
set_option quotPrecheck false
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
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "E" => (originalNativeCompactLieEquiv (n + 1)).symm.trans
  (originalCompactTangentEquiv (n + 1))

variable {U V : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]

/-- Intertwining all native compact matrix operators is equivalent to
intertwining all original algebraic compact tangent operators. -/
theorem originalMatrix_intertwines_iff_tangent
    (dU : RationalRepresentation A₀ U) (dV : RationalRepresentation A₀ V)
    (f : U →ₗ[ℂ] V) :
    (∀ Y : M, ∀ u, f (originalCompactMatrixAction (n + 1) dU Y u) =
      originalCompactMatrixAction (n + 1) dV Y (f u)) ↔
    ∀ D : AlgebraicGroupLieAlgebra ℂ A, ∀ u,
      f (LinearMap.tensorComponent (tangentFunctional A D) (dU.coact u)) =
        LinearMap.tensorComponent (tangentFunctional A D) (dV.coact (f u)) := by
  constructor
  · intro h D u
    obtain ⟨Y, rfl⟩ := (E).surjective D
    exact h Y u
  · intro h Y u
    exact h ((E) Y) u

/-- The same equivalence holds for invariant subspaces. It concerns the
literal original tangent action, without a connectedness assumption. -/
theorem originalMatrix_stable_iff_tangent
    (d : RationalRepresentation A₀ U) (N : Submodule ℂ U) :
    (∀ Y : M, ∀ u ∈ N, originalCompactMatrixAction (n + 1) d Y u ∈ N) ↔
    ∀ D : AlgebraicGroupLieAlgebra ℂ A, ∀ u ∈ N,
      LinearMap.tensorComponent (tangentFunctional A D) (d.coact u) ∈ N := by
  constructor
  · intro h D u hu
    obtain ⟨Y, rfl⟩ := (E).surjective D
    exact h Y u hu
  · intro h Y u hu
    exact h ((E) Y) u hu

/-- A native matrix tensor intertwiner already intertwines every
original algebraic compact tangent on the rational tensor coaction. -/
theorem MatrixTensorIntertwiner.original_tangent
    (δ η : CompactType A₀) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (d : RationalRepresentation A₀ W)
    (f : MatrixTensorIntertwiner
      (originalCompactMatrixAction (n + 1) δ.action)
      (originalCompactMatrixAction (n + 1) d)
      (originalCompactMatrixAction (n + 1) η.action)) :
    ∀ D : AlgebraicGroupLieAlgebra ℂ A, ∀ v,
      f.toLinearMap (LinearMap.tensorComponent (tangentFunctional A D) (η.action.coact v)) =
        LinearMap.tensorComponent (tangentFunctional A D)
          ((compactPieriTensorCoaction δ d).coact (f.toLinearMap v)) := by
  apply (originalMatrix_intertwines_iff_tangent η.action
    (compactPieriTensorCoaction δ d) f.toLinearMap).mp
  intro Y v
  rw [originalCompactPieriTensor_matrixAction, matrixTensorLieHom_apply]
  exact f.intertwines Y v

/-- The same tensor intertwiner is rationally equivariant for the original
connected compact algebraic group. -/
def MatrixTensorIntertwiner.original_rational_algebraic
    (δ η : CompactType A₀) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (d : RationalRepresentation A₀ W)
    (f : MatrixTensorIntertwiner
      (originalCompactMatrixAction (n + 1) δ.action)
      (originalCompactMatrixAction (n + 1) d)
      (originalCompactMatrixAction (n + 1) η.action)) :
    letI := η.action
    letI := compactPieriTensorCoaction δ d
    TauCeti.Comodule.Hom ℂ A (Fin η.dim → ℂ) ((Fin δ.dim → ℂ) ⊗[ℂ] W) := by
  letI := η.action
  letI := compactPieriTensorCoaction δ d
  let P := originalSymplecticCartanPair (n + 1)
  exact ⟨f.toLinearMap, P.colinear_of_compactTangentIntertwining
    (compactCoordinateAlgebraicPointsSeparate (n + 1))
    (compactOriginalCoordinate_connected (n + 1)) f.toLinearMap
    (f.original_tangent δ η d)⟩

end ClassicalFPP.SectionFour
