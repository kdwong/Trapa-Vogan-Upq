import ClassicalFPP.SectionFourGeneralLinearDifferential
import ClassicalFPP.SectionFourOriginalTangentIntertwiner

/-! Infinitesimal intertwiners and invariant subspaces of the original
compact coordinate Hopf algebra are rational. -/

noncomputable section
open Matrix LieAlgebra WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct ContDiff Manifold Matrix.Norms.Operator

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix.GeneralLinearGroup (Fin n) ℂ
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "I" => 𝓘(ℝ, M)
local notation "ε" => originalCompactGeneralLinearPoint n

private local instance restrictReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance restrictTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- Intertwining all original algebraic tangents implies equivariance
for every actual complex general linear point. -/
theorem originalCompact_tangent_intertwiner_atPoint
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (dU : TauCeti.Comodule ℂ A U) (dV : TauCeti.Comodule ℂ A V)
    (f : U →ₗ[ℂ] V)
    (hf : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ∀ u,
      f (LinearMap.tensorComponent (tangentFunctional A D) (dU.coact u)) =
        LinearMap.tensorComponent (tangentFunctional A D) (dV.coact (f u))) :
    ∀ g : G, ∀ u,
      f (atPoint (ε g).ofConv dU u) = atPoint (ε g).ofConv dV (f u) := by
  letI := connectedSpace_generalLinearComplex n
  have hU := isSmoothFiniteRepresentation_of_coordinates I ε
    (originalCompactGeneralLinearPoint_contMDiff n) dU
  have hV := isSmoothFiniteRepresentation_of_coordinates I ε
    (originalCompactGeneralLinearPoint_contMDiff n) dV
  apply isIntertwining_of_finiteRepresentationDifferential inferInstance inferInstance
    ((pointRepresentation dU).comp ε) ((pointRepresentation dV).comp ε) hU hV f
  intro X u
  rw [originalCompactFiniteDifferential_eq, originalCompactFiniteDifferential_eq]
  exact hf (originalCompactAnalyticTangent n X) u

/-- An infinitesimal intertwiner is a morphism of the original rational
compact representations, on the original vector spaces. -/
def originalCompact_tangent_intertwiner_rational
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (dU : TauCeti.Comodule ℂ A U) (dV : TauCeti.Comodule ℂ A V)
    (f : U →ₗ[ℂ] V)
    (hf : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ∀ u,
      f (LinearMap.tensorComponent (tangentFunctional A D) (dU.coact u)) =
        LinearMap.tensorComponent (tangentFunctional A D) (dV.coact (f u))) :
    letI := dU
    letI := dV
    TauCeti.Comodule.Hom ℂ A U V := by
  letI := dU
  letI := dV
  refine ⟨f, ?_⟩
  apply colinear_of_separatingPoints (fun g : G ↦ (ε g).ofConv)
    (originalCompactGeneralLinearPoint_separating n) f
  exact originalCompact_tangent_intertwiner_atPoint n dU dV f hf

/-- Stability under the original algebraic tangent implies stability
under all original complex points. -/
theorem originalCompact_tangent_stable_atPoint
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (d : TauCeti.Comodule ℂ A V) (N : Submodule ℂ V)
    (hN : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ∀ v ∈ N,
      LinearMap.tensorComponent (tangentFunctional A D) (d.coact v) ∈ N) :
    ∀ p : A →ₐ[ℂ] ℂ, ∀ v ∈ N, atPoint p d v ∈ N := by
  letI := connectedSpace_generalLinearComplex n
  have hρ := isSmoothFiniteRepresentation_of_coordinates I ε
    (originalCompactGeneralLinearPoint_contMDiff n) d
  have hg : ∀ g : G, ∀ v ∈ N, atPoint (ε g).ofConv d v ∈ N := by
    apply submodule_invariant_of_finiteRepresentationDifferential inferInstance
      ((pointRepresentation d).comp ε) hρ N
    intro X v hv
    rw [originalCompactFiniteDifferential_eq]
    exact hN (originalCompactAnalyticTangent n X) v hv
  intro p v hv
  obtain ⟨g, hg'⟩ := originalCompactGeneralLinearPoint_surjective n (toConv p)
  have he := hg g v hv
  change atPoint (ε g).ofConv d v ∈ N at he
  rw [hg'] at he
  exact he

/-- The original matrix differential of every simple rational compact
type is irreducible; no infinitesimal irreducibility is assumed. -/
theorem originalCompactType_matrixIrreducible {m : ℕ}
    (δ : CompactType (compactSymplecticCoordinateAlgebra (m + 1))) :
    MatrixActionIrreducible (originalCompactMatrixAction (m + 1) δ.action) := by
  letI := δ.action
  refine ⟨δ.simple.1, ?_⟩
  intro N hN
  have ht := (originalMatrix_stable_iff_tangent δ.action N).mp hN
  have hp := originalCompact_tangent_stable_atPoint (m + 1) δ.action N ht
  let S := subcomoduleOfAlgebraicPoints (compactCoordinateAlgebraicPointsSeparate (m + 1))
    δ.action N hp
  rcases δ.simple.2 S with h | h
  · exact Or.inl (congrArg TauCeti.Subcomodule.toSubmodule h)
  · exact Or.inr (congrArg TauCeti.Subcomodule.toSubmodule h)

/-- The matrix tensor intertwiner supplied by the general multiplicity
theorem is a rational compact intertwiner in the original representation. -/
def MatrixTensorIntertwiner.original_rational
    {m : ℕ}
    (δ η : CompactType (compactSymplecticCoordinateAlgebra (m + 1)))
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (d : RationalRepresentation (compactSymplecticCoordinateAlgebra (m + 1)) W)
    (f : MatrixTensorIntertwiner
      (originalCompactMatrixAction (m + 1) δ.action)
      (originalCompactMatrixAction (m + 1) d)
      (originalCompactMatrixAction (m + 1) η.action)) :
    letI := η.action
    letI := compactPieriTensorCoaction δ d
    TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (m + 1))
      (Fin η.dim → ℂ) ((Fin δ.dim → ℂ) ⊗[ℂ] W) :=
  originalCompact_tangent_intertwiner_rational (m + 1) η.action
    (compactPieriTensorCoaction δ d) f.toLinearMap (f.original_tangent δ η d)

end ClassicalFPP.SectionFour
