import ClassicalFPP.PairTensor
import ClassicalFPP.RationalFiniteDual

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (hA : AlgebraicPointsSeparate A)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "Tᵛ" => Module.Dual ℂ T.V
local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)
local notation "CT" => finiteDual T.coaction hA

private def dualAction : g →ₗ⁅ℂ⁆ Module.End ℂ Tᵛ :=
  letI := LieRingModule.compLieHom T.V T.action
  letI := LieModule.compLieHom T.V T.action
  LieModule.toEnd ℂ g Tᵛ

omit [FiniteDimensional ℂ T.V] in
private theorem dualAction_apply (x : g) (f : Tᵛ) (v : T.V) :
    dualAction T x f v = -f (T.action x v) := rfl

/-- The contragredient of a finite-dimensional algebraic joint module. -/
abbrev finiteDualModule : Representations.{u} P :=
  Representations.ofCoefficients (ModuleCat.of ℂ Tᵛ) (dualAction T)
    (CT) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro D
      let _ := T.coaction
      let _ := CT
      apply LinearMap.ext
      intro f
      apply LinearMap.ext
      intro v
      rw [dualAction_apply, finiteDual_differential]
      exact congrArg (fun t ↦ -f t) (LinearMap.congr_fun (T.differential D) v)
    · let _ := P.adjoint
      let _ := CT
      let _ := tensor ℂ A g Tᵛ
      let F := TensorProduct.lift (dualAction T).toLinearMap
      refine ⟨⟨F, ?_⟩, rfl⟩
      apply colinear_of_algebraicPoints hA
      intro p w
      have h : F.comp (atPoint p (tensor ℂ A g Tᵛ)) = (atPoint p CT).comp F := by
        apply TensorProduct.ext'
        intro x f
        let r : Points := toConv p
        rw [LinearMap.comp_apply, atPoint_tensor p P.adjoint CT]
        change dualAction T (atPoint r.ofConv P.adjoint x) (atPoint r.ofConv CT f) =
          atPoint r.ofConv CT (dualAction T x f)
        apply LinearMap.ext
        intro v
        simp only [dualAction_apply, finiteDual_atPoint]
        rw [T.atPoint_action, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
      exact LinearMap.congr_fun h w

@[simp] theorem finiteDualModule_action_apply (x : g) (f : Tᵛ) (v : T.V) :
    (show Tᵛ from (finiteDualModule hA T).action x f) v = -f (T.action x v) := rfl

@[simp] theorem finiteDualModule_atPoint (p : Points) (f : Tᵛ) (v : T.V) :
    (show Tᵛ from atPoint p.ofConv (finiteDualModule hA T).coaction f) v = f (atPoint (p⁻¹).ofConv T.coaction v) := by
  simp only [finiteDualModule, coaction_ofCoefficients]
  exact finiteDual_atPoint T.coaction hA p f v


omit [FiniteDimensional ℂ T.V] in
/-- The transpose of a morphism between finite-dimensional algebraic joint modules. -/
def finiteDualModuleMap {T T' : Representations.{u} P} [FiniteDimensional ℂ T.V]
    [FiniteDimensional ℂ T'.V] (f : T ⟶ T') :
    finiteDualModule hA T' ⟶ finiteDualModule hA T :=
  ofMap (linearMap f).dualMap (by
    refine ⟨?_, ?_⟩
    · intro x φ
      apply LinearMap.ext
      intro v
      let u : Module.Dual ℂ T'.V := φ
      change -u (T'.action x (linearMap f v)) = -u (linearMap f (T.action x v))
      exact congrArg (fun z ↦ -u z) ((morphism_intertwines f).1 x v).symm
    · symm
      apply colinear_of_algebraicPoints hA
      intro p φ
      apply LinearMap.ext
      intro v
      let q : Points := toConv p
      change (show Module.Dual ℂ T'.V from atPoint q.ofConv (finiteDualModule hA T').coaction φ) (linearMap f v) =
        (show Module.Dual ℂ T.V from atPoint q.ofConv (finiteDualModule hA T).coaction ((linearMap f).dualMap φ)) v
      refine (finiteDualModule_atPoint hA T' q φ (linearMap f v)).trans ?_
      refine Eq.trans ?_ (finiteDualModule_atPoint hA T q ((linearMap f).dualMap φ) v).symm
      exact congrArg (show Module.Dual ℂ T'.V from φ) (atPoint_natural (q⁻¹).ofConv
        (linearMap f) (morphism_intertwines f).2.symm v))

omit [FiniteDimensional ℂ T.V] in
@[simp] theorem finiteDualModuleMap_apply {T T' : Representations.{u} P} [FiniteDimensional ℂ T.V]
    [FiniteDimensional ℂ T'.V] (f : T ⟶ T') (φ : Module.Dual ℂ T'.V) (v : T.V) :
    (show Module.Dual ℂ T.V from linearMap (finiteDualModuleMap hA f) φ) v = φ (linearMap f v) := rfl

end ClassicalFPP.Representations
