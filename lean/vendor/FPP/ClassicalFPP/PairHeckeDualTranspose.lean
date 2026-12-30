import ClassicalFPP.CompactContragredient
import ClassicalFPP.PairHeckeEquivariant
import ClassicalFPP.PairRestrictedDual

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke WithConv
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι g : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation]
  (X : Representations P) (hC : AlgebraicPointsSeparate C)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "Xdual" => Representations.restrictedDualModule X hC hP
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ (Representations.action Xdual)

private abbrev dualEvaluation : (Xdual).V →ₗ[ℂ] Module.Dual ℂ X.V :=
  restrictedDualEvaluation X.coaction hC

local notation "ε" => dualEvaluation X hC hP

private theorem enveloping_transpose (u : U) :
    ∃ A : Module.End ℂ X.V, ∀ (t : (Xdual).V) (v : X.V), ε (ρ u t) v = ε t (A v) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    refine ⟨-(X.action x : Module.End ℂ X.V), fun t v ↦ ?_⟩
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, LinearMap.neg_apply, map_neg]
    exact Representations.restrictedDualModule_action_apply X hC hP x t v
  | algebraMap z =>
    refine ⟨z • LinearMap.id, fun t v ↦ ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul]
  | add u w hu hw =>
    obtain ⟨A, hA⟩ := hu
    obtain ⟨B, hB⟩ := hw
    exact ⟨A + B, fun t v ↦ by
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hA, hB,
        LinearMap.add_apply, map_add]⟩
  | mul u w hu hw =>
    obtain ⟨A, hA⟩ := hu
    obtain ⟨B, hB⟩ := hw
    exact ⟨B.comp A, fun t v ↦ by
      rw [map_mul, Module.End.mul_apply, hA, hB, LinearMap.comp_apply]⟩

variable (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)

local notation "ℋ" => algebra D hD hfin P hP
local notation "j" => tensorQuotient D hD hfin P hP
local notation "π" => action D hD hfin hP Xdual

/-- Each Hecke operator on the rational dual is induced by transposition of a linear
endomorphism of the original module. -/
theorem rationalDual_action_has_transpose (k : ℋ) :
    ∃ A : Module.End ℂ X.V, ∀ (t : (Xdual).V) (v : X.V), ε (π k t) v = ε t (A v) := by
  have hj : Function.Surjective j :=
    (quotient_surjective D hD hfin P hP).comp (ofTensor_surjective D hD hfin P hP)
  obtain ⟨z, rfl⟩ := hj k
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, fun t v ↦ by rw [map_zero, map_zero, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨A, hA⟩ := hx
    obtain ⟨B, hB⟩ := hy
    exact ⟨A + B, fun t v ↦ by
      rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hA, hB,
        LinearMap.add_apply, map_add]⟩
  | tmul u f =>
    obtain ⟨A, hA⟩ := enveloping_transpose X hC hP u
    let B : Module.End ℂ X.V :=
      (LinearMap.tensorComponent (convolutionAntipode (f : C⋆)).ofConv).comp X.coact
    refine ⟨B.comp A, fun t v ↦ ?_⟩
    rw [pairAction_tmul_apply, hA]
    have ec := congrArg (fun d : TauCeti.Comodule ℂ C (Xdual).V ↦ d.coact t)
      (show (Xdual).coaction = restrictedDualCoaction X.coaction hC from
        (inferInstance : P.Presentation).action_injective (Representations.action_coaction (Xdual)))
    refine (congrArg (fun v' ↦ ε (LinearMap.tensorComponent (f : C⋆).ofConv v') (A v)) ec).trans ?_
    exact LinearMap.congr_fun
      (restrictedDual_fullDualAction X.coaction hC (f : C⋆) t) (A v)

end ClassicalFPP.PairHecke
