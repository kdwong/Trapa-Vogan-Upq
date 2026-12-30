import ClassicalFPP.AdjointPairAction
import ClassicalFPP.AdjunctionProjection
import ClassicalFPP.ZuckermanTensorProjection

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C D) x = ⁅P.inclusion D, x⁆)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)

local notation "T" => adjointModule P hP hder
local notation "T₀" => restrictCompact r (T)
local notation "Res" => restrictCompactFunctor r
local notation "F" => tensorRight (T) hC
local notation "F₀" => tensorRight (T₀) hB
local notation "μ" => adjointActionNatTrans P hP hder hC

private theorem restrictAdjoint_atPoint (p : B →ₐ[ℂ] ℂ) (x : g) :
    atPoint p (T₀).coaction x = atPoint p Q.adjoint x := by
  rw [restrictCompact_coaction, adjointModule_coaction]
  let k : (g ⊗[ℂ] B) →ₗ[ℂ] g := LinearMap.tensorComponent p.toLinearMap
  change k (r.coordinate.toCoalgHom.toLinearMap.lTensor g (P.adjoint.coact x)) =
    k (Q.adjoint.coact x)
  exact congrArg k (LinearMap.congr_fun r.adjoint_eq x).symm

/-- Evaluation by the ambient Lie algebra, viewed as a representation of the smaller compact group. -/
def restrictedAdjointAction : F₀ ⟶ 𝟭 (Representations.{u} Q) :=
  actionAlongNatTrans hB (T₀) (LinearMap.id : (T₀).V →ₗ[ℂ] g) (fun _ _ ↦ rfl)
    (restrictAdjoint_atPoint r hP hder)

local notation "ν" => restrictedAdjointAction r hP hder hB

@[simp] theorem restrictedAdjointAction_apply (Y : Representations.{u} Q) (v : Y.V) (x : g) :
    linearMap ((ν).app Y) (v ⊗ₜ[ℂ] x) = Y.action x v := rfl

/-- Compact restriction commutes with evaluation by the ambient Lie algebra. -/
theorem restrictCompact_adjointAction (X : Representations.{u} P) :
    (restrictCompactTensorIso r hC hB (T)).hom.app X ≫ (ν).app ((Res).obj X) =
      (Res).map ((μ).app X) := by
  apply hom_ext
  apply TensorProduct.ext'
  intro v x
  rfl

variable [FiniteDimensional ℂ g]

local instance ambientAdjoint_finiteDimensional : FiniteDimensional ℂ (T).V :=
  inferInstanceAs (FiniteDimensional ℂ g)

local instance restrictedAdjoint_finiteDimensional : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ g)

local notation "G" => tensorRight (finiteDualModule hC (T)) hC
local notation "G₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "μᵛ" => adjointActionCurried P hP hder hC
local notation "νᵛ" => transposeTensorEvaluation hB (T₀) (ν)
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "η" => zuckermanTensorDualIso r hC hB (T) hP

set_option maxHeartbeats 800000 in
/-- Under ordinary Zuckerman induction the projection formula carries the
transpose of the ambient action to the transpose of the restricted action. -/
theorem zuckerman_adjointAction (Y : Representations.{u} Q) :
    (μᵛ).app ((Γ).obj Y) ≫ (η).hom.app Y = (Γ).map ((νᵛ).app Y) :=
  rightAdjointProjection_transpose (restrictCompactZuckermanAdjunction r hP)
    (tensorDualAdjunction hC (T)) (tensorDualAdjunction hB (T₀))
    (restrictCompactTensorIso r hC hB (T)) (μ) (ν)
    (restrictCompact_adjointAction r hP hder hC hB) Y

local instance restrictedAdjointDual_preservesInjectives : (G₀).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (tensorDualAdjunction hB (T₀))

variable (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "RΓ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap

set_option maxHeartbeats 1000000 in
/-- The transpose of the ambient Lie algebra action on right derived Zuckerman
induction is obtained by applying the derived functor to the restricted action. -/
theorem zuckermanDerived_adjointAction (Y : Representations.{u} Q)
    (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    (μᵛ).app ((RΓ n).obj Y) ≫
      (zuckermanDerivedTensorDualIsoObj r hC hB (T) hP hQ Y I n).hom =
        (RΓ n).map ((νᵛ).app Y) := by
  let _ := enoughInjectives hQ
  exact RightDerived.projectionIsoObj_app_compatibility Γ G G₀ η n (μᵛ) (νᵛ)
    (zuckerman_adjointAction r hP hder hC hB) I

end ClassicalFPP.Representations
