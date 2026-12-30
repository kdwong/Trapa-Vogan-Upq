import ClassicalFPP.PairTensorAdjunction
import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.PairTensorCoinvariantAdjunction

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {B g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = P.inclusion)
  (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp j.toLinearMap)
  (hB : AlgebraicPointsSeparate B)

local notation "R" => restrictLieFunctor j hj ha

theorem restrictLieFunctor_coaction (X : Representations.{u} P) :
    ((R).obj X).coaction = X.coaction :=
  inflate_coaction j hj ha X

theorem finiteDual_coaction (T : Representations.{u} P) [FiniteDimensional ℂ T.V] :
    (finiteDualModule hB T).coaction = finiteDual T.coaction hB :=
  (inferInstance : P.Presentation).action_injective (action_coaction (finiteDualModule hB T))

section

set_option allowUnsafeReducibility true in
attribute [local reducible] restrictLieFunctor inflate Langlands.HarishChandra.ofActions

set_option maxHeartbeats 120000

private theorem restrictedTensorAction (X T : Representations.{u} P) (x : h) :
    (tensorProduct X T hB).action (j x) =
      (tensorProduct ((R).obj X) ((R).obj T) hB).action x := by
  apply TensorProduct.ext'
  intro v w
  exact (tensorProduct_action_tmul X T hB (j x) v w).trans
    (tensorProduct_action_tmul ((R).obj X) ((R).obj T) hB x v w).symm

private theorem restrictionPoint (X : Representations.{u} P) (p : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint p ((R).obj X).coaction v = atPoint p X.coaction v := by
  rw [restrictLieFunctor_coaction]

private theorem restrictedTensorPoint (X T : Representations.{u} P) (p : B →ₐ[ℂ] ℂ) :
    atPoint p ((R).obj (tensorProduct X T hB)).coaction =
      atPoint p (tensorProduct ((R).obj X) ((R).obj T) hB).coaction := by
  apply TensorProduct.ext'
  intro v w
  refine (restrictionPoint j hj ha (tensorProduct X T hB) p (v ⊗ₜ[ℂ] w)).trans ?_
  refine (tensorProduct_atPoint hB X T p v w).trans ?_
  refine Eq.trans ?_ (tensorProduct_atPoint hB ((R).obj X) ((R).obj T) p v w).symm
  exact congrArg₂ (fun a : X.V ↦ fun b : T.V ↦ a ⊗ₜ[ℂ] b)
    (restrictionPoint j hj ha X p v).symm (restrictionPoint j hj ha T p w).symm

private def restrictLieTensorIsoApp (X T : Representations.{u} P) :
    (R).obj (tensorProduct X T hB) ≅ tensorProduct ((R).obj X) ((R).obj T) hB := by
  refine isoOfLinearEquiv (X := (R).obj (tensorProduct X T hB))
    (Y := tensorProduct ((R).obj X) ((R).obj T) hB)
    (LinearEquiv.refl ℂ (X.V ⊗[ℂ] T.V))
    ⟨(fun x ↦ LinearMap.congr_fun (restrictedTensorAction j hj ha hB X T x)), ?_⟩
  symm
  apply colinear_of_algebraicPoints hB
  exact fun p v ↦ LinearMap.congr_fun (restrictedTensorPoint j hj ha hB X T p) v

end

/-- Restriction of a Lie algebra action commutes with tensor products. -/
def restrictLieTensorIso (T : Representations.{u} P) :
    tensorRight T hB ⋙ (R) ≅ (R) ⋙ tensorRight ((R).obj T) hB :=
  NatIso.ofComponents (fun X ↦ restrictLieTensorIsoApp j hj ha hB X T)
    (fun _ ↦ hom_ext rfl)

variable (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local instance restrictLieFinite : FiniteDimensional ℂ ((R).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

set_option backward.isDefEq.respectTransparency false in
/-- The finite contragredient commutes with restriction of the Lie action. -/
def restrictLieFiniteDualIso :
    (R).obj (finiteDualModule hB T) ≅ finiteDualModule hB ((R).obj T) := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ _) ⟨?_, ?_⟩
  · intro x f
    apply LinearMap.ext
    intro v
    exact (finiteDualModule_action_apply hB T (j x) f v).trans
      (finiteDualModule_action_apply hB ((R).obj T) x f v).symm
  · symm
    apply colinear_of_algebraicPoints hB
    intro p f
    let p' := WithConv.toConv p
    apply LinearMap.ext
    intro v
    refine (congrArg (fun φ : Module.Dual ℂ T.V ↦ φ v)
      (restrictionPoint j hj ha (finiteDualModule hB T) p f)).trans ?_
    refine (finiteDualModule_atPoint hB T p' f v).trans ?_
    refine Eq.trans ?_ (finiteDualModule_atPoint hB ((R).obj T) p' f v).symm
    exact congrArg (fun t : T.V ↦ (show Module.Dual ℂ T.V from f) t)
      (restrictionPoint j hj ha T (p'⁻¹).ofConv v).symm

/-- Restriction commutes with tensoring by a finite contragredient. -/
def restrictLieTensorDualIso :
    tensorRight (finiteDualModule hB T) hB ⋙ (R) ≅
      (R) ⋙ tensorRight (finiteDualModule hB ((R).obj T)) hB :=
  restrictLieTensorIso j hj ha hB (finiteDualModule hB T) ≪≫
    Functor.isoWhiskerLeft (R) (tensorRightFactorIso hB (restrictLieFiniteDualIso j hj ha hB T))

end ClassicalFPP.Representations
