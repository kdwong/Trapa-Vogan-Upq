import ClassicalFPP.ConjugateComodule
import ClassicalFPP.CoordinateTangentConjugation
import ClassicalFPP.PairRestrictedDual
import ClassicalFPP.HermitianDual

noncomputable section

open scoped ComplexConjugate TensorProduct
open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Compatible conjugations of the coordinate and Lie algebras of an algebraic real pair. -/
structure PairConjugation {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates B g) where
  coordinate : CoordinateConjugation B
  lie : g ≃ₛₗ[starRingEnd ℂ] g
  involutive : Function.Involutive lie
  bracket : ∀ x y, lie ⁅x, y⁆ = ⁅lie x, lie y⁆
  adjoint : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) x,
    lie (atPoint p.ofConv P.adjoint x) =
      atPoint (coordinate.point p).ofConv P.adjoint (lie x)
  inclusion : ∀ D, lie (P.inclusion D) = P.inclusion (coordinate.tangent D)

namespace Representations

universe b u
variable {B : Type b} {g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation] (X : Representations.{u} P) (γ : PairConjugation P)
  (hB : AlgebraicPointsSeparate B)

local notation "Vbar" => ConjugateSpace X.V
local notation "e" => ConjugateSpace.of X.V
local notation "Cbar" => conjugateCoaction γ.coordinate X.coaction hB

private def conjugateAction : g →ₗ⁅ℂ⁆ Module.End ℂ Vbar where
  toFun x := (e).conjRingEquiv (X.action (γ.lie x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := (e).surjective z
    change e (X.action (γ.lie (a • x)) ((e).symm (e v))) =
      a • e (X.action (γ.lie x) ((e).symm (e v)))
    rw [(e).symm_apply_apply, map_smulₛₗ, map_smul, LinearMap.smul_apply, map_smulₛₗ]
    simp
  map_lie' := by
    intro x y
    rw [γ.bracket, LieHom.map_lie]
    simp only [Ring.lie_def, map_sub, map_mul]

@[simp] private theorem conjugateAction_apply (x : g) (v : X.V) :
    conjugateAction X γ x (e v) = e (X.action (γ.lie x) v) := by
  change e (X.action (γ.lie x) ((e).symm (e v))) = _
  rw [(e).symm_apply_apply]

/-- Conjugation of a module for a real algebraic pair. -/
abbrev conjugateModule : Representations.{u} P :=
  Representations.ofCoefficients (ModuleCat.of ℂ Vbar) (conjugateAction X γ)
    (Cbar) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro D
      apply LinearMap.ext
      intro z
      obtain ⟨v, rfl⟩ := (e).surjective z
      change conjugateAction X γ (P.inclusion D) (e v) =
        LinearMap.tensorComponent (tangentFunctional B D)
          (conjugateCoactionMap γ.coordinate X.coaction (e v))
      rw [conjugateAction_apply, conjugateCoactionMap_component, γ.coordinate.functional_tangent,
        γ.inclusion]
      exact congrArg e (LinearMap.congr_fun (X.differential (γ.coordinate.tangent D)) v)
    · let _ := Cbar
      let _ := P.adjoint
      let _ := tensor ℂ B g Vbar
      let F := TensorProduct.lift (conjugateAction X γ).toLinearMap
      refine ⟨⟨F, ?_⟩, rfl⟩
      apply colinear_of_algebraicPoints hB
      intro p
      change ∀ z, F (atPoint p (tensor ℂ B g Vbar) z) = atPoint p Cbar (F z)
      have he : F.comp (atPoint p (tensor ℂ B g Vbar)) = (atPoint p Cbar).comp F := by
        apply TensorProduct.ext'
        intro x z
        obtain ⟨v, rfl⟩ := (e).surjective z
        let q : WithConv (B →ₐ[ℂ] ℂ) := toConv p
        simp only [LinearMap.comp_apply, atPoint_tensor p P.adjoint Cbar, F,
          TensorProduct.lift.tmul, LieHom.coe_toLinearMap]
        change conjugateAction X γ (atPoint q.ofConv P.adjoint x) (atPoint q.ofConv Cbar (e v)) =
          atPoint q.ofConv Cbar (conjugateAction X γ x (e v))
        rw [conjugateCoaction_atPoint, conjugateAction_apply, γ.adjoint,
          conjugateAction_apply, conjugateCoaction_atPoint, X.atPoint_action]
      exact LinearMap.congr_fun he

/-- The rational Hermitian dual is the restricted dual of the conjugate module. -/
def restrictedHermitianDual (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    Representations.{max b u} P :=
  restrictedDualModule (conjugateModule X γ hB) hB hP

@[simp] theorem conjugateModule_coaction : (conjugateModule X γ hB).coaction = Cbar :=
  R.action_injective (Representations.action_coaction (conjugateModule X γ hB))

theorem restrictedHermitianDual_coaction
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    (restrictedHermitianDual X γ hB hP).coaction =
      restrictedDualCoaction (conjugateModule X γ hB).coaction hB :=
  R.action_injective (Representations.action_coaction (restrictedHermitianDual X γ hB hP))

local notation "E" =>
  restrictedDualEvaluation (Representations.coaction (conjugateModule X γ hB)) hB

/-- Evaluation of a rational Hermitian functional as an ordinary conjugate-linear functional. -/
def restrictedHermitianEvaluation (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    (restrictedHermitianDual X γ hB hP).V →ₗ[ℂ] FullHermitianDual X.V where
  toFun f := (E f).comp (e).toLinearMap
  map_add' f g := LinearMap.ext fun v ↦ LinearMap.congr_fun ((E).map_add f g) (e v)
  map_smul' a f := LinearMap.ext fun v ↦ LinearMap.congr_fun ((E).map_smul a f) (e v)

theorem restrictedHermitianEvaluation_injective
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) :
    Function.Injective (restrictedHermitianEvaluation X γ hB hP) := by
  intro f f' hf
  apply restrictedDualEvaluation_injective (conjugateModule X γ hB).coaction hB
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := (e).surjective z
  exact LinearMap.congr_fun hf v

/-- Evaluating the action on a rational Hermitian functional gives the real-form contragredient. -/
theorem restrictedHermitianDual_action_apply
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (x : g)
    (f : (restrictedHermitianDual X γ hB hP).V) (v : X.V) :
    restrictedHermitianEvaluation X γ hB hP ((restrictedHermitianDual X γ hB hP).action x f) v =
      -restrictedHermitianEvaluation X γ hB hP f (X.action (γ.lie x) v) := by
  change E ((restrictedDualModule (conjugateModule X γ hB) hB hP).action x f) (e v) =
    -E f (e (X.action (γ.lie x) v))
  exact (restrictedDualModule_action_apply (conjugateModule X γ hB) hB hP x f (e v)).trans
    (congrArg (fun z ↦ -E f z) (conjugateAction_apply X γ x v))

/-- Evaluating the point action on a rational Hermitian functional conjugates the inverse point. -/
theorem restrictedHermitianDual_atPoint
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (p : WithConv (B →ₐ[ℂ] ℂ)) (f : (restrictedHermitianDual X γ hB hP).V) (v : X.V) :
    restrictedHermitianEvaluation X γ hB hP
      (atPoint p.ofConv (restrictedHermitianDual X γ hB hP).coaction f) v =
      restrictedHermitianEvaluation X γ hB hP f (atPoint (γ.coordinate.point p⁻¹).ofConv X.coaction v) := by
  rw [restrictedHermitianDual_coaction]
  change E (atPoint p.ofConv (restrictedDualCoaction (conjugateModule X γ hB).coaction hB) f) (e v) =
    E f (e (atPoint (γ.coordinate.point p⁻¹).ofConv X.coaction v))
  have he : atPoint (p⁻¹).ofConv (conjugateModule X γ hB).coaction (e v) =
      e (atPoint (γ.coordinate.point p⁻¹).ofConv X.coaction v) :=
    by rw [conjugateModule_coaction]; exact conjugateCoaction_atPoint γ.coordinate X.coaction hB p⁻¹ v
  exact (restrictedDual_atPoint (conjugateModule X γ hB).coaction hB p f (e v)).trans
    (congrArg (E f) he)

section Lift

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (d : TauCeti.Comodule ℂ B Y)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (f : Y →ₗ[ℂ] FullHermitianDual X.V)
  (hf : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (y : Y) (v : X.V),
    f (atPoint p.ofConv d y) v = f y (atPoint (γ.coordinate.point p⁻¹).ofConv X.coaction v))

private def conjugateFunctional : Y →ₗ[ℂ] Module.Dual ℂ Vbar :=
    { toFun := fun y ↦ (f y).comp (e).symm.toLinearMap
      map_add' := fun y z ↦ LinearMap.ext fun v ↦ LinearMap.congr_fun (f.map_add y z) _
      map_smul' := fun a y ↦ LinearMap.ext fun v ↦ LinearMap.congr_fun (f.map_smul a y) _ }

include hf in
private theorem conjugateFunctional_natural (p : WithConv (B →ₐ[ℂ] ℂ)) (y : Y) (z : Vbar) :
    conjugateFunctional X f (atPoint p.ofConv d y) z =
      conjugateFunctional X f y (atPoint (p⁻¹).ofConv (conjugateModule X γ hB).coaction z) := by
    obtain ⟨v, rfl⟩ := (e).surjective z
    rw [conjugateModule_coaction]
    change f (atPoint p.ofConv d y) ((e).symm (e v)) =
      f y ((e).symm (atPoint (p⁻¹).ofConv Cbar (e v)))
    rw [(e).symm_apply_apply, conjugateCoaction_atPoint, (e).symm_apply_apply]
    exact hf p y v

include hf in
/-- A rationally equivariant linear map into the full Hermitian dual lifts to its rational part. -/
def restrictedHermitianLift :
    letI := d
    letI := (restrictedHermitianDual X γ hB hP).coaction
    Hom ℂ B Y (restrictedHermitianDual X γ hB hP).V := by
  letI := d
  letI := (restrictedHermitianDual X γ hB hP).coaction
  let c := (conjugateModule X γ hB).coaction
  let F := conjugateFunctional X f
  have hF := conjugateFunctional_natural X γ hB d f hf
  let G := restrictedDualLift c hB d F hF
  refine ⟨G.toLinearMap, ?_⟩
  change G.toLinearMap.rTensor B ∘ₗ d.coact =
    (restrictedHermitianDual X γ hB hP).coact.comp G.toLinearMap
  unfold coact
  rw [restrictedHermitianDual_coaction]
  exact G.map_coact

theorem restrictedHermitianLift_evaluation (y : Y) (v : X.V) :
    letI := d
    letI := (restrictedHermitianDual X γ hB hP).coaction
    restrictedHermitianEvaluation X γ hB hP (restrictedHermitianLift X γ hB d hP f hf y) v =
      f y v := by
  let := d
  let := (restrictedHermitianDual X γ hB hP).coaction
  let c := (conjugateModule X γ hB).coaction
  let := restrictedDualCoaction c hB
  let F := conjugateFunctional X f
  have hF := conjugateFunctional_natural X γ hB d f hf
  change restrictedDualEvaluation c hB (restrictedDualLift c hB d F hF y) (e v) = f y v
  exact (LinearMap.congr_fun (restrictedDualLift_evaluation c hB d F hF y) (e v)).trans
    (congrArg (f y) ((e).symm_apply_apply v))

end Lift

end Representations
end ClassicalFPP
