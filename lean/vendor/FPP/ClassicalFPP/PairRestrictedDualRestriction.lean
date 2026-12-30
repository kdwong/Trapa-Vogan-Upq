import ClassicalFPP.PairRestrictedDualFunctor
import ClassicalFPP.CompactRestrictionFunctor

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)

local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)
local notation "Points'" => WithConv (C →ₐ[ℂ] ℂ)

private def pullPoint : Points →* Points' where
  toFun p := toConv (p.ofConv.comp r.coordinate.toAlgHom)
  map_one' := by
    apply WithConv.ofConv_injective
    ext x
    change (1 : Points) (r.coordinate x) = (1 : Points') x
    rw [AlgHom.convOne_apply, AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply r.coordinate]
  map_mul' p q := by
    apply WithConv.ofConv_injective
    exact AlgHom.convMul_comp_bialgHom_distrib p q r.coordinate

/-- The homomorphism of algebraic point groups induced by compact restriction. -/
abbrev restrictCompactPoints : Points →* Points' := pullPoint r

/-- Ordinary restriction evaluates points by pulling them back along the coordinate map. -/
theorem restrictCompact_atPoint (Y : Representations.{u} P) (p : B →ₐ[ℂ] ℂ) (v : Y.V) :
    atPoint p (restrictCompact r Y).coaction v =
      atPoint (p.comp r.coordinate.toAlgHom) Y.coaction v := by
  rw [restrictCompact_coaction]
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap (Y.coact v)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

variable (X : Representations.{u} P) (hC : AlgebraicPointsSeparate C)
  (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "V₀" => restrictCompact r X
local notation "W" => restrictedDualModule X hC hP
local notation "W₀" => restrictCompact r W
local notation "T" => restrictedDualModule V₀ hB hQ
local notation "evW" => restrictedDualEvaluation X.coaction hC
local notation "evT" => restrictedDualEvaluation (Representations.coaction V₀) hB

private theorem evaluation_restrictCompact_point (p : Points)
    (f : RestrictedDual X.coaction hC) (v : X.V) :
    evW (atPoint p.ofConv (W₀).coaction f) v =
      evW f (atPoint p⁻¹.ofConv (V₀).coaction v) := by
  have hp : atPoint p.ofConv (W₀).coaction f = atPoint ((pullPoint r) p).ofConv (W).coaction f :=
    restrictCompact_atPoint r W p.ofConv f
  have hv : atPoint p⁻¹.ofConv (V₀).coaction v =
      atPoint ((pullPoint r) p⁻¹).ofConv X.coaction v :=
    restrictCompact_atPoint r X p⁻¹.ofConv v
  have h := restrictedDual_atPoint X.coaction hC ((pullPoint r) p) f v
  rw [map_inv] at hv
  rw [restrictedDualModule_coaction] at hp
  exact (congrArg (fun z ↦ evW z v) hp).trans (h.trans (congrArg (evW f) hv).symm)

private def compactDualRestrictionLift :
    letI := (W₀).coaction
    letI := (T).coaction
    Hom ℂ B (W₀).V (T).V := by
  letI := (W₀).coaction
  letI := (T).coaction
  let F := restrictedDualLift (V₀).coaction hB (W₀).coaction evW
    (evaluation_restrictCompact_point r X hC hP)
  refine ⟨F.toLinearMap, ?_⟩
  change F.toLinearMap.rTensor B ∘ₗ (W₀).coact = (T).coact.comp F.toLinearMap
  unfold coact
  rw [restrictedDualModule_coaction]
  exact F.map_coact

/-- A rational functional for the larger compact group remains rational on restriction. -/
def restrictCompactDual : W₀ ⟶ T := by
  letI := (W₀).coaction
  letI := (T).coaction
  let F := compactDualRestrictionLift r X hC hB hP hQ
  have he (f : (W₀).V) (v : X.V) : evT (F f) v = evW f v :=
    LinearMap.congr_fun
      (restrictedDualLift_evaluation (V₀).coaction hB (W₀).coaction evW
        (evaluation_restrictCompact_point r X hC hP) f) v
  refine ofMap F.toLinearMap ⟨?_, F.map_coact.symm⟩
  intro x f
  apply restrictedDualEvaluation_injective (V₀).coaction hB
  apply LinearMap.ext
  intro v
  change evT (F ((W).action x f)) v = evT ((T).action x (F f)) v
  calc
    _ = evW ((W).action x f) v := he _ _
    _ = -evW f (X.action x v) := restrictedDualModule_action_apply X hC hP x f v
    _ = -evT (F f) (X.action x v) := congrArg Neg.neg (he f (X.action x v)).symm
    _ = _ := (restrictedDualModule_action_apply V₀ hB hQ x (F f) v).symm

@[simp] theorem restrictCompactDual_evaluation (f : (W₀).V) (v : X.V) :
    evT (linearMap (restrictCompactDual r X hC hB hP hQ) f) v = evW f v :=
  LinearMap.congr_fun
    (restrictedDualLift_evaluation (V₀).coaction hB (W₀).coaction evW
      (evaluation_restrictCompact_point r X hC hP) f) v

theorem restrictCompactDual_injective :
    Function.Injective (linearMap (restrictCompactDual r X hC hB hP hQ)) := by
  intro f f' h
  apply restrictedDualEvaluation_injective X.coaction hC
  apply LinearMap.ext
  intro v
  exact (restrictCompactDual_evaluation r X hC hB hP hQ f v).symm.trans
    ((congrArg (fun z ↦ evT z v) h).trans (restrictCompactDual_evaluation r X hC hB hP hQ f' v))

end ClassicalFPP.Representations
