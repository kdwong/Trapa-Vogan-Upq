import ClassicalFPP.PairTensorAdjunction
import ClassicalFPP.EnvelopingCoaction

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates A g) [R : P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (x : g),
      coactComponent (tangentFunctional A D) x = ⁅P.inclusion D, x⁆)

/-- The Lie algebra with the adjoint actions of the algebraic pair. -/
def adjointModule : Representations.{u} P :=
  Representations.ofCoefficients (ModuleCat.of ℂ g) (LieAlgebra.ad ℂ g)
    (P.adjoint) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · exact fun D ↦ LinearMap.ext (fun x ↦ (hder D x).symm)
    · let _ := P.adjoint
      let _ := tensor ℂ A g g
      refine ⟨⟨TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap, ?_⟩, rfl⟩
      apply TensorProduct.ext'
      intro x y
      change (TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap).rTensor A
        ((tensor ℂ A g g).coact (x ⊗ₜ[ℂ] y)) = P.adjoint.coact ⁅x, y⁆
      rw [tensor_coact, tensorCoact_tmul, hP x y]

theorem adjointModule_coaction : (adjointModule P hP hder).coaction = P.adjoint :=
  R.action_injective (action_coaction (adjointModule P hP hder))

section Evaluation

variable {P}
  (hA : AlgebraicPointsSeparate A) (U : Representations.{u} P) (e : U.V →ₗ[ℂ] g)
  (hLie : ∀ y t, e (U.action y t) = ⁅y, e t⁆)
  (hPoint : ∀ (p : A →ₐ[ℂ] ℂ) (t : U.V),
    e (atPoint p U.coaction t) = atPoint p P.adjoint (e t))

/-- Evaluation of the action along a morphism into the adjoint representation. -/
def actionAlong (X : Representations.{u} P) : (tensorRight U hA).obj X ⟶ X := by
  let L := (TensorProduct.lift (X.action.toLinearMap.comp e)).comp
    (TensorProduct.comm ℂ X.V U.V).toLinearMap
  have hL (v : X.V) (t : U.V) : L (v ⊗ₜ[ℂ] t) = X.action (e t) v := rfl
  refine ofMap L ⟨?_, ?_⟩
  · intro y z
    have h : L.comp (((tensorRight U hA).obj X).action y) = (X.action y).comp L := by
      apply TensorProduct.ext'
      intro v t
      have hx := LinearMap.congr_fun (X.action.map_lie y (e t)) v
      change X.action ⁅y, e t⁆ v = ⁅X.action y, X.action (e t)⁆ v at hx
      change L ((tensorProduct X U hA).action y (v ⊗ₜ[ℂ] t)) = X.action y (L (v ⊗ₜ[ℂ] t))
      rw [tensorProduct_action_tmul X U hA, map_add]
      simp only [hL, hLie, hx, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply]
      abel
    exact LinearMap.congr_fun h z
  · symm
    apply colinear_of_algebraicPoints hA
    intro p z
    have he : L.comp (atPoint p ((tensorRight U hA).obj X).coaction) =
        (atPoint p X.coaction).comp L := by
      apply TensorProduct.ext'
      intro v t
      change L (atPoint p (tensorProduct X U hA).coaction (v ⊗ₜ[ℂ] t)) =
        atPoint p X.coaction (L (v ⊗ₜ[ℂ] t))
      calc
        _ = L (atPoint p X.coaction v ⊗ₜ[ℂ] atPoint p U.coaction t) :=
          congrArg L (tensorProduct_atPoint hA X U p v t)
        _ = _ := by
          rw [hL, hL, hPoint]
          exact (atPoint_action X p (e t) v).symm
    exact LinearMap.congr_fun he z

@[simp] theorem actionAlong_apply (X : Representations.{u} P) (v : X.V) (t : U.V) :
    linearMap (actionAlong hA U e hLie hPoint X) (v ⊗ₜ[ℂ] t) = X.action (e t) v := rfl

/-- Evaluation of the action is natural in the module on which it acts. -/
def actionAlongNatTrans : tensorRight U hA ⟶ 𝟭 (Representations.{u} P) where
  app := actionAlong hA U e hLie hPoint
  naturality {X Y} f := by
    apply hom_ext
    apply TensorProduct.ext'
    intro v t
    exact ((morphism_intertwines f).1 (e t) v).symm

end Evaluation

variable (hA : AlgebraicPointsSeparate A)

local notation "a" => adjointModule P hP hder
local notation "T" => tensorRight (a) hA

/-- The evaluation of the Lie algebra action is a morphism of algebraic joint modules. -/
def adjointAction (X : Representations.{u} P) : (T).obj X ⟶ X :=
  actionAlong hA (a) LinearMap.id (fun _ _ ↦ rfl) (by
    intro p t
    rw [adjointModule_coaction]
    rfl) X

@[simp] theorem adjointAction_apply (X : Representations.{u} P) (v : X.V) (x : g) :
    linearMap (adjointAction P hP hder hA X) (v ⊗ₜ[ℂ] x) = X.action x v := rfl

/-- The evaluation of the Lie algebra action is natural in the coefficient module. -/
def adjointActionNatTrans : T ⟶ 𝟭 (Representations.{u} P) :=
  actionAlongNatTrans hA (a) LinearMap.id (fun _ _ ↦ rfl) (by
    intro p t
    rw [adjointModule_coaction]
    rfl)

/-- Transposing a natural evaluation gives a natural map into the functor
of tensoring by the dual coefficient. -/
def transposeTensorEvaluation {P₀ : GKCoordinates A g} [P₀.Presentation] (U : Representations.{u} P₀)
    [FiniteDimensional ℂ U.V] (μ : tensorRight U hA ⟶ 𝟭 (Representations.{u} P₀)) :
    𝟭 (Representations.{u} P₀) ⟶ tensorRight (finiteDualModule hA U) hA where
  app X := (tensorDualAdjunction hA U).homEquiv X X (μ.app X)
  naturality {X Y} f := by
    let adj := tensorDualAdjunction hA U
    change f ≫ adj.homEquiv Y Y (μ.app Y) =
      adj.homEquiv X X (μ.app X) ≫ (tensorRight (finiteDualModule hA U) hA).map f
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
    exact congrArg (adj.homEquiv X Y) (μ.naturality f)

variable [FiniteDimensional ℂ g]

local instance adjointModule_finiteDimensional : FiniteDimensional ℂ (a).V :=
  inferInstanceAs (FiniteDimensional ℂ g)

local notation "D" => tensorRight (finiteDualModule hA (a)) hA

/-- Transposing the action expresses it as a natural morphism into the
tensor product with the dual of the adjoint representation. -/
def adjointActionCurried : 𝟭 (Representations.{u} P) ⟶ D :=
  transposeTensorEvaluation hA (a) (adjointActionNatTrans P hP hder hA)

end ClassicalFPP.Representations
