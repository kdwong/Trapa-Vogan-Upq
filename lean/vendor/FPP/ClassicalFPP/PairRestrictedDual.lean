import ClassicalFPP.CofreeLieAction
import ClassicalFPP.PairTensor
import ClassicalFPP.RestrictedDualCoefficients

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe b u

variable {B : Type b} {g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)
    (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Vdual" => Module.Dual ℂ X.V
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)
local notation "Cofree" => cofree (B := B) (H := Vdual)
local notation "Rdual" => RestrictedDual X.coaction hB
local notation "S" => restrictedDualSubcomodule X.coaction hB
local notation "ε" => cofreeCounit (B := B) (H := Vdual)
local notation "ev" => restrictedDualEvaluation X.coaction hB

private abbrev algebraicDualAction : g →ₗ⁅ℂ⁆ Module.End ℂ Vdual :=
  letI := LieRingModule.compLieHom X.V X.action
  letI := LieModule.compLieHom X.V X.action
  LieModule.toEnd ℂ g Vdual

private theorem algebraicDualAction_apply (x : g) (f : Vdual) (v : X.V) :
    algebraicDualAction X x f v = -f (X.action x v) := rfl

local notation "aDual" => algebraicDualAction X
local notation "act" => CofreeLieAction.action P.adjoint hP aDual

private theorem counit_atPoint (p : Points) (t : Vdual ⊗[ℂ] B) :
    ε (atPoint p.ofConv Cofree t) = LinearMap.tensorComponent p.ofConv.toLinearMap t :=
  cofreeCounit_tensorComponent p.ofConv.toLinearMap t

local instance pairRestrictedDualCofree : TauCeti.Comodule ℂ B (Vdual ⊗[ℂ] B) := Cofree

include hB in
private theorem restrictedDual_stable (x : g) (t : Vdual ⊗[ℂ] B) (ht : t ∈ S) :
    act x t ∈ S := by
  apply (mem_restrictedDualSubspace X.coaction _).mpr
  intro p v
  have e := (mem_restrictedDualSubspace X.coaction _).mp ht
  rw [← counit_atPoint, CofreeLieAction.action_atPoint, CofreeLieAction.counit_intertwines,
    algebraicDualAction_apply, counit_atPoint, e, CofreeLieAction.counit_intertwines,
    algebraicDualAction_apply, X.atPoint_action, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]

include hB in
private theorem restrictedDual_tangent (D : AlgebraicGroupLieAlgebra ℂ B) (t : Vdual ⊗[ℂ] B)
    (ht : t ∈ S) :
    act (P.inclusion D) t = coactComponent (tangentFunctional B D) t := by
  let _ := restrictedDualCoaction X.coaction hB
  let z : Rdual := ⟨t, ht⟩
  let u : Rdual := ⟨act (P.inclusion D) t, restrictedDual_stable X hB hP (P.inclusion D) t ht⟩
  let w : Rdual := coactComponent (tangentFunctional B D) z
  have h : u = w := by
    apply restrictedDualEvaluation_injective X.coaction hB
    apply LinearMap.ext
    intro v
    have he : ev u v = -ev z (X.action (P.inclusion D) v) := by
      change ε (act (P.inclusion D) t) v = -ε t (X.action (P.inclusion D) v)
      rw [CofreeLieAction.counit_intertwines, algebraicDualAction_apply]
    rw [he, restrictedDual_differential]
    exact congrArg (fun y ↦ -ev z y) (LinearMap.congr_fun (X.differential D) v)
  have he := congrArg (fun z : Rdual ↦ (z : Vdual ⊗[ℂ] B)) h
  have hd := RationalComodule.differential_natural D (S).subtype z
  exact he.trans hd.symm

/-- The rational contragredient of an algebraic joint module. -/
def restrictedDualModule : Representations.{max b u} P :=
  Representations.ofStableSubcomodule (P := P) act S (restrictedDual_stable X hB hP)
    (restrictedDual_tangent X hB hP) (CofreeLieAction.covariance P.adjoint hP aDual)

/-- Evaluation of the dual Lie action is the ordinary negative transpose. -/
theorem restrictedDualModule_action_apply (x : g) (f : Rdual) (v : X.V) :
    ev ((restrictedDualModule X hB hP).action x f) v = -ev f (X.action x v) := by
  change ε (act x (f : Vdual ⊗[ℂ] B)) v = -ε (f : Vdual ⊗[ℂ] B) (X.action x v)
  rw [CofreeLieAction.counit_intertwines, algebraicDualAction_apply]

end ClassicalFPP.Representations
