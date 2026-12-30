import ClassicalFPP.BernsteinDerived
import ClassicalFPP.LeftDerivedProjection
import ClassicalFPP.PairHeckeLieRestriction
import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.BernsteinCompactGeneration
import ClassicalFPP.BernsteinRightEvaluation
import ClassicalFPP.HeckeLieInclusion
import ClassicalFPP.ParabolicInflation

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local reducible] Representations.inflate
attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (H : LieSubalgebra ℂ g) {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P₀ : GKCoordinates C H} [P₀.Presentation] {Q₀ : GKCoordinates B H} [Q₀.Presentation]
  (r₀ : GKCoordinates.CompactRestriction P₀ Q₀)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hP₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)
  (hQ₀ : EnvelopingCoaction.PreservesBracket Q₀.adjoint)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)
  (X : Representations.{u} Q)

local notation "Z" => Representations.inflate H.incl iq hq X
local notation "𝕌" => UniversalEnvelopingAlgebra ℂ H
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ X.action
local notation "ρ₀" => UniversalEnvelopingAlgebra.lift ℂ (Representations.action (Representations.inflate H.incl iq hq X))
local notation "Uincl" => TauCeti.UniversalEnvelopingAlgebra.map ℂ H.incl
local notation "G₀" => bernsteinCompactGenerator D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z
local notation "T₀" => bernsteinTmul D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z
local notation "W" => weakLieInclusion D hD hDfin hP hP₀ H.incl hp
local notation "O₀" => rightTensorEquiv D hD hDfin P₀ hP₀
local notation "q₀" => quotient D hD hDfin P₀ hP₀
local notation "evW" => weakRightEvaluation D hD hDfin P hP ρ G₀

private def compactBernsteinTmulLinear :
    algebra D hD hDfin P₀ hP₀ →ₗ[ℂ] X.V →ₗ[ℂ]
      bernsteinCarrier D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z :=
  let A := action S hS hSfin hQ₀ Z
  let L : algebra S hS hSfin Q₀ hQ₀ →ₗ[ℂ] Module.End ℂ X.V :=
    { toFun := A, map_add' := map_add A, map_smul' := map_smul A }
  TensorProduct.curry (BalancedTensor.relations
    (restrictionRightLinear D hD hDfin S hS hSfin r₀ hP₀ hQ₀) L).mkQ

local notation "Tlin" => compactBernsteinTmulLinear D hD hDfin S hS hSfin H r₀ hP₀ hQ₀ hq iq X


private theorem compactBernsteinTmulLinear_apply (a : algebra D hD hDfin P₀ hP₀) (x : X.V) :
    Tlin a x = T₀ a x := rfl

private theorem coefficientEnvelopingRestriction : (ρ).comp Uincl = ρ₀ := by
  apply EnvelopingCoaction.algHom_ext_ι
  intro x
  rw [AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι]
  exact (UniversalEnvelopingAlgebra.lift_ι_apply ℂ X.action (H.incl x)).trans
    (UniversalEnvelopingAlgebra.lift_ι_apply ℂ (X.action.comp H.incl) x).symm

set_option maxHeartbeats 1200000 in
private theorem evalW_weakLieInclusion (a : weakAlgebra D hD hDfin P₀ hP₀) (x : X.V) :
    evW (W a) x = Tlin (q₀ a) x := by
  let K := bernsteinCarrier D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z
  let w : weakAlgebra D hD hDfin P₀ hP₀ →ₗ[ℂ] weakAlgebra D hD hDfin P hP :=
    { toFun := W, map_add' := map_add W, map_smul' := map_smul W }
  let q : weakAlgebra D hD hDfin P₀ hP₀ →ₗ[ℂ] algebra D hD hDfin P₀ hP₀ :=
    { toFun := q₀, map_add' := map_add q₀, map_smul' := map_smul q₀ }
  let eK : (X.V →ₗ[ℂ] K) →ₗ[ℂ] K := LinearMap.applyₗ (R := ℂ) x
  let F : weakAlgebra D hD hDfin P₀ hP₀ →ₗ[ℂ] K := eK.comp ((evW).comp w)
  let G : weakAlgebra D hD hDfin P₀ hP₀ →ₗ[ℂ] K := eK.comp ((Tlin).comp q)
  let O : 𝕌 ⊗[ℂ] ℛ ≃ₗ[ℂ] (weakAlgebra D hD hDfin P₀ hP₀ : Type _) := O₀
  have he : F.comp O.toLinearMap = G.comp O.toLinearMap := by
    apply TensorProduct.ext'
    intro u f
    let a₀ := compactTensorQuotient D hD hDfin P₀ hP₀ f
    let z := u ⊗ₜ[ℂ] f
    let u' := Uincl u
    have hu : ρ u' x = ρ₀ u x :=
      LinearMap.congr_fun (DFunLike.congr_fun (coefficientEnvelopingRestriction H hq iq X) u) x
    have hL : evW (W (O z)) x = T₀ a₀ (ρ₀ u x) := by
      calc
        _ = evW (rightTensorEquiv D hD hDfin P hP (u' ⊗ₜ[ℂ] f)) x :=
          congrArg (fun b : weakAlgebra D hD hDfin P hP ↦ evW b x)
            (weakLieInclusion_rightTensorEquiv_tmul D hD hDfin hP hP₀ H.incl hp u f)
        _ = G₀ (f ⊗ₜ[ℂ] ρ u' x) :=
          weakRightEvaluation_rightTensorEquiv_tmul D hD hDfin P hP ρ G₀ u' f x
        _ = T₀ a₀ (ρ u' x) :=
          bernsteinCompactGenerator_tmul D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z f (ρ u' x)
        _ = _ := congrArg (T₀ a₀) hu
    have hR : Tlin (q₀ (O z)) x = T₀ a₀ (ρ₀ u x) := by
      calc
        _ = T₀ (rightTensorQuotient D hD hDfin P₀ hP₀ z) x :=
          compactBernsteinTmulLinear_apply D hD hDfin S hS hSfin H r₀ hP₀ hQ₀ hq iq X _ x
        _ = T₀ (rightEnvelopingQuotient D hD hDfin P₀ hP₀ u a₀) x :=
          congrArg (fun a : algebra D hD hDfin P₀ hP₀ ↦ T₀ a x)
            (rightTensorQuotient_tmul D hD hDfin P₀ hP₀ u f)
        _ = _ := bernsteinTmul_rightEnveloping D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z a₀ u x
    exact hL.trans hR.symm
  exact LinearMap.congr_fun ((LinearMap.cancel_right O.surjective).mp he) a


include hp ip in
set_option maxHeartbeats 750000 in
private theorem evalW_differentialRelation (Y : AlgebraicGroupLieAlgebra ℂ C) (f : ℛ) :
    evW (differentialRelation D hD hDfin P hP Y f) = 0 := by
  apply LinearMap.ext
  intro x
  let a := differentialRelation D hD hDfin P₀ hP₀ Y f
  have ha : q₀ a = 0 := by
    change q₀ (differentialRelation D hD hDfin P₀ hP₀ Y f) = 0
    rw [differentialRelation, map_sub, quotient_differential, sub_self]
  have hi := weakLieInclusion_differentialRelation D hD hDfin hP hP₀ H.incl hp ip Y f
  change evW (differentialRelation D hD hDfin P hP Y f) x = 0
  calc
    _ = evW (W a) x := congrArg (fun b : weakAlgebra D hD hDfin P hP ↦ evW b x) hi.symm
    _ = Tlin (q₀ a) x := evalW_weakLieInclusion D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq iq X a x
    _ = 0 := by simp only [ha, map_zero, LinearMap.zero_apply]


variable (hC : AlgebraicPointsSeparate C)
  (hder : letI := P.adjoint
    ∀ (Y : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C Y) x = ⁅P.inclusion Y, x⁆)
  (hconj : ∀ (p : WithConv (C →ₐ[ℂ] ℂ)) (Y : AlgebraicGroupLieAlgebra ℂ C),
    atPoint p.ofConv P.adjoint (P.inclusion Y) = P.inclusion (conjugateTangent p Y))

/-- Evaluation of ambient Hecke tensors with coefficients in the inducing module
and values in Bernstein induction for the compact Lie subpair. -/
def compactLieBernsteinEvaluation :
    algebra D hD hDfin P hP →ₗ[ℂ] X.V →ₗ[ℂ]
      bernsteinCarrier D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z :=
  rightEvaluation D hD hDfin P hP ρ G₀ hC hder hconj
    (evalW_differentialRelation D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X)


local notation "A" => algebra D hD hDfin P hP
local notation "A₀" => algebra D hD hDfin P₀ hP₀
local notation "B₀" => bernsteinCarrier D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z
local notation "ev" => compactLieBernsteinEvaluation D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X hC hder hconj
local notation "ιK" => lieInclusion D hD hDfin hP hP₀ H.incl hp ip
local notation "θ" => compactTensorQuotient D hD hDfin P hP
local notation "θ₀" => compactTensorQuotient D hD hDfin P₀ hP₀

set_option maxHeartbeats 650000 in
private theorem eval_lieInclusion (a : A₀) (x : X.V) :
    ev (ιK a) x = T₀ a x := by
  have hs : Function.Surjective (fun w : weakAlgebra D hD hDfin P₀ hP₀ ↦ q₀ w) :=
    quotient_surjective D hD hDfin P₀ hP₀
  have he (w : weakAlgebra D hD hDfin P₀ hP₀) : ev (ιK (q₀ w)) x = T₀ (q₀ w) x :=
    (evalW_weakLieInclusion D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq iq X w x).trans
      (compactBernsteinTmulLinear_apply D hD hDfin S hS hSfin H r₀ hP₀ hQ₀ hq iq X (q₀ w) x)
  exact ((hs.forall (p := fun b : A₀ ↦ ev (ιK b) x = T₀ b x)).mpr he) a


variable (r : GKCoordinates.CompactRestriction P Q)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hrs : r.coordinate.toAlgHom = r₀.coordinate.toAlgHom)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ℬ" => (CompactHecke.algebra S : Type _)
local notation "B⋆" => WithConv (B →ₗ[ℂ] ℂ)
local notation "pull" => CompactHecke.pullback r.coordinate.toCoalgHom
local notation "pull₀" => CompactHecke.pullback r₀.coordinate.toCoalgHom
local notation "RC" => rightCompactQuotient D hD hDfin P hP
local notation "RC₀" => rightCompactQuotient D hD hDfin P₀ hP₀
local notation "RE" => rightEnvelopingQuotient D hD hDfin P hP
local notation "RE₀" => rightEnvelopingQuotient D hD hDfin P₀ hP₀
local notation "BInd" => bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X
local notation "T" => bernsteinTmul D hD hDfin S hS hSfin r hP hQ X

include hrs in
private theorem pullback_eq (f : B⋆) : pull f = pull₀ f := by
  apply WithConv.ext
  apply LinearMap.ext
  intro c
  exact congrArg f.ofConv (DFunLike.congr_fun hrs c)

include hrs in
private theorem lieInclusion_compactMultiplier (a : A₀) (f : B⋆) :
    ιK (RC₀ (pull₀ f) a) = RC (pull f) (ιK a) := by
  exact (lieInclusion_rightCompactQuotient D hD hDfin hP hP₀ H.incl hp ip (pull₀ f) a).trans
    (congrArg (fun f' ↦ RC f' (ιK a)) (pullback_eq (H := H) (r₀ := r₀) (r := r) (hrs := hrs) f).symm)

set_option maxHeartbeats 650000 in
private theorem eval_rightEnveloping (u : U) (a : A) (x : X.V) :
    ev (RE u a) x = ev a (ρ u x) :=
  rightEvaluation_rightEnveloping D hD hDfin P hP ρ G₀ hC hder hconj
    (evalW_differentialRelation D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X) u a x

include hrs in
set_option maxHeartbeats 850000 in
private theorem eval_compactMultiplier (f : ℛ) (k : ℬ) (x : X.V) :
    letI := X.coaction
    ev (RC (pull (k : B⋆)) (θ f)) x =
      ev (θ f) (CompactHecke.comoduleAction X.V (k : B⋆) x) := by
  let _ := X.coaction
  let k₀ := RC₀ (pull₀ (k : B⋆)) (θ₀ f)
  let y := CompactHecke.comoduleAction X.V (k : B⋆) x
  have hi : ιK (θ₀ f) = θ f :=
    lieInclusion_compactTensorQuotient D hD hDfin hP hP₀ H.incl hp ip f
  have hr : ιK k₀ = RC (pull (k : B⋆)) (θ f) :=
    (lieInclusion_compactMultiplier D hD hDfin H r₀ hP hP₀ hp ip r hrs (θ₀ f) (k : B⋆)).trans
      (congrArg (RC (pull (k : B⋆))) hi)
  have e := eval_lieInclusion D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X hC hder hconj
  calc
    _ = ev (ιK k₀) x := congrArg (fun a : A ↦ ev a x) hr.symm
    _ = T₀ k₀ x := e k₀ x
    _ = T₀ (θ₀ f) y := by
      have ee := bernsteinTmul_rightCompact D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z (θ₀ f) k x
      rw [Representations.inflate_coaction] at ee
      exact ee
    _ = ev (ιK (θ₀ f)) y := (e (θ₀ f) y).symm
    _ = _ := congrArg (fun a : A ↦ ev a y) hi

/-- Evaluation defines a map from ambient Bernstein induction to Bernstein
induction for the compact Lie subpair. -/
def toCompactLieBernstein : BInd →ₗ[ℂ] B₀ :=
  bernsteinEvaluationLift D hD hDfin S hS hSfin r hP hQ X ev
    (eval_rightEnveloping D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X hC hder hconj)
    (eval_compactMultiplier D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X hC hder hconj r hrs)

@[simp] theorem toCompactLieBernstein_tmul (a : A) (x : X.V) :
    toCompactLieBernstein D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X hC hder hconj r hQ hrs
      (T a x) = ev a x := rfl

private def inclusionEvaluation : A₀ →ₗ[ℂ] X.V →ₗ[ℂ] BInd :=
  let L : A₀ →ₗ[ℂ] A := { toFun := ιK, map_add' := map_add ιK, map_smul' := map_smul ιK }
  (bernsteinTmulLinear D hD hDfin S hS hSfin r hP hQ X).comp L

local notation "evι" => inclusionEvaluation D hD hDfin S hS hSfin H hP hP₀ hp ip X r hQ

set_option maxHeartbeats 850000 in
private theorem inclusionEvaluation_rightEnveloping (u : 𝕌) (a : A₀) (x : X.V) :
    evι (RE₀ u a) x = evι a (ρ₀ u x) := by
  change T (ιK (RE₀ u a)) x = T (ιK a) (ρ₀ u x)
  calc
    _ = T (RE (Uincl u) (ιK a)) x := congrArg (fun b : A ↦ T b x)
      (lieInclusion_rightEnvelopingQuotient D hD hDfin hP hP₀ H.incl hp ip u a)
    _ = T (ιK a) (ρ (Uincl u) x) :=
      bernsteinTmul_rightEnveloping D hD hDfin S hS hSfin r hP hQ X (ιK a) (Uincl u) x
    _ = _ := congrArg (T (ιK a))
      (LinearMap.congr_fun (DFunLike.congr_fun (coefficientEnvelopingRestriction H hq iq X) u) x)

include hrs in
set_option maxHeartbeats 850000 in
private theorem inclusionEvaluation_compactOriginal (f : ℛ) (k : ℬ) (x : X.V) :
    letI := X.coaction
    evι (RC₀ (pull₀ (k : B⋆)) (θ₀ f)) x =
      evι (θ₀ f) (CompactHecke.comoduleAction X.V (k : B⋆) x) := by
  let _ := X.coaction
  change T (ιK (RC₀ (pull₀ (k : B⋆)) (θ₀ f))) x =
    T (ιK (θ₀ f)) (CompactHecke.comoduleAction X.V (k : B⋆) x)
  calc
    _ = T (RC (pull (k : B⋆)) (ιK (θ₀ f))) x := congrArg (fun a : A ↦ T a x)
      (lieInclusion_compactMultiplier D hD hDfin H r₀ hP hP₀ hp ip r hrs (θ₀ f) (k : B⋆))
    _ = _ := bernsteinTmul_rightCompact D hD hDfin S hS hSfin r hP hQ X (ιK (θ₀ f)) k x

include hrs in
set_option maxHeartbeats 850000 in
private theorem inclusionEvaluation_compactMultiplier :
    letI : TauCeti.Comodule ℂ B X.V := Representations.coaction (Z)
    ∀ (f : ℛ) (k : ℬ) (x : X.V), evι (RC₀ (pull₀ (k : B⋆)) (θ₀ f)) x =
      evι (θ₀ f) (CompactHecke.comoduleAction X.V (k : B⋆) x) := by
  intro f k x
  let eval : TauCeti.Comodule ℂ B X.V → X.V := fun d ↦
    letI := d
    CompactHecke.comoduleAction X.V (k : B⋆) x
  exact (inclusionEvaluation_compactOriginal D hD hDfin S hS hSfin H r₀ hP hP₀ hp ip X r hQ
    hrs f k x).trans (congrArg (evι (θ₀ f))
      (congrArg eval (Representations.inflate_coaction H.incl iq hq X)).symm)

set_option maxHeartbeats 1200000 in
/-- The inclusion of the compact Lie algebra induces a map in the other
direction on Bernstein induction. -/
def fromCompactLieBernstein : B₀ →ₗ[ℂ] BInd :=
  bernsteinEvaluationLift D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z evι
    (inclusionEvaluation_rightEnveloping D hD hDfin S hS hSfin H hP hP₀ hp hq ip iq X r hQ)
    (inclusionEvaluation_compactMultiplier D hD hDfin S hS hSfin H r₀ hP hP₀ hp hq ip iq X r hQ hrs)

@[simp] theorem fromCompactLieBernstein_tmul (a : A₀) (x : X.V) :
    fromCompactLieBernstein D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X r hQ hrs
      (T₀ a x) = T (ιK a) x := rfl



local notation "toK" => toCompactLieBernstein D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X hC hder hconj r hQ hrs
local notation "fromK" => fromCompactLieBernstein D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X r hQ hrs

set_option maxHeartbeats 1200000 in
/-- The two comparison maps are inverse on the compact generators of Bernstein induction. -/
def compactLieBernsteinLinearEquiv : BInd ≃ₗ[ℂ] B₀ := by
  let F : BInd →ₗ[ℂ] B₀ := toK
  let G : B₀ →ₗ[ℂ] BInd := fromK
  have hi (f : ℛ) : ιK (θ₀ f) = θ f :=
    lieInclusion_compactTensorQuotient D hD hDfin hP hP₀ H.incl hp ip f
  have hf (f : ℛ) (x : X.V) : F (T (θ f) x) = T₀ (θ₀ f) x := by
    change ev (θ f) x = T₀ (θ₀ f) x
    exact (congrArg (fun a : A ↦ ev a x) (hi f).symm).trans
      (eval_lieInclusion D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X hC hder hconj (θ₀ f) x)
  have hg (f : ℛ) (x : X.V) : G (T₀ (θ₀ f) x) = T (θ f) x := by
    change T (ιK (θ₀ f)) x = T (θ f) x
    exact congrArg (fun a : A ↦ T a x) (hi f)
  refine LinearEquiv.ofLinearMap F G ?_ ?_
  · apply (LinearMap.cancel_right
      (bernsteinCompactGenerator_surjective D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z)).mp
    apply TensorProduct.ext'
    intro f x
    change F (G (T₀ (θ₀ f) x)) = T₀ (θ₀ f) x
    exact (congrArg F (hg f x)).trans (hf f x)
  · apply (LinearMap.cancel_right
      (bernsteinCompactGenerator_surjective D hD hDfin S hS hSfin r hP hQ X)).mp
    apply TensorProduct.ext'
    intro f x
    change G (F (T (θ f) x)) = T (θ f) x
    exact (congrArg G (hf f x)).trans (hg f x)



local notation "a" => bernsteinAction D hD hDfin S hS hSfin r hP hQ X
local notation "a₀" => bernsteinAction D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z

set_option maxHeartbeats 1000000 in
private theorem fromCompactLieBernstein_intertwinesHecke (k : A₀) (v : B₀) :
    fromK (a₀ k v) = a (ιK k) (fromK v) := by
  let F : B₀ →ₗ[ℂ] BInd := fromK
  let Aact := a (ιK k)
  let Aact₀ := a₀ k
  have h : (F.comp Aact₀).comp G₀ = (Aact.comp F).comp G₀ := by
    apply TensorProduct.ext'
    intro f x
    change F (a₀ k (T₀ (θ₀ f) x)) = a (ιK k) (F (T₀ (θ₀ f) x))
    calc
      _ = F (T₀ (k * θ₀ f) x) := congrArg F
        (bernsteinAction_tmul D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z k (θ₀ f) x)
      _ = T (ιK (k * θ₀ f)) x := rfl
      _ = T (ιK k * ιK (θ₀ f)) x :=
        congrArg (fun l : A ↦ T l x) ((ιK).map_mul k (θ₀ f))
      _ = a (ιK k) (T (ιK (θ₀ f)) x) :=
        (bernsteinAction_tmul D hD hDfin S hS hSfin r hP hQ X (ιK k) (ιK (θ₀ f)) x).symm
      _ = _ := rfl
  exact LinearMap.congr_fun ((LinearMap.cancel_right
    (bernsteinCompactGenerator_surjective D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z)).mp h) v

local notation "BG" => bernsteinGKModule D hD hDfin S hS hSfin r hP hQ X
local notation "BK" => bernsteinGKModule D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z
local notation "equivK" => compactLieBernsteinLinearEquiv D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq X hC hder hconj r hQ hrs

set_option maxHeartbeats 1000000 in
/-- Ordinary Bernstein induction at the ambient Lie algebra restricts to ordinary
Bernstein induction at the compact Lie algebra. -/
def compactLieBernsteinPairIso : Representations.inflate H.incl ip hp BG ≅ BK := by
  have hf : (BK).Intertwines (Representations.inflate H.incl ip hp BG) fromK :=
    recoverGKModule_intertwines_lieInclusion D hD hDfin hP hP₀ H.incl hp ip a₀ a
      (bernstein_localUnit D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Z)
      (bernstein_localUnit D hD hDfin S hS hSfin r hP hQ X) fromK
      (fromCompactLieBernstein_intertwinesHecke D hD hDfin S hS hSfin H r₀
        hP hP₀ hQ₀ hp hq ip iq X r hQ hrs)
  exact (Representations.isoOfLinearEquiv (equivK).symm hf).symm



local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Ind₀" => bernsteinFunctor D hD hDfin S hS hSfin r₀ hP₀ hQ₀
local notation "Res" => Representations.restrictLieFunctor H.incl ip hp
local notation "Res₀" => Representations.restrictLieFunctor H.incl iq hq

set_option maxHeartbeats 1250000 in
/-- Ordinary Bernstein induction commutes with restriction of the Lie algebra. -/
def bernsteinLieRestrictionIso : Ind ⋙ Res ≅ Res₀ ⋙ Ind₀ := by
  let E (Y : Representations.{u} Q) :=
    compactLieBernsteinPairIso D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀
      hp hq ip iq Y hC hder hconj r hQ hrs
  let F (Y : Representations.{u} Q) :=
    fromCompactLieBernstein D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀ hp hq ip iq Y r hQ hrs
  refine (NatIso.ofComponents (F := Res₀ ⋙ Ind₀) (G := Ind ⋙ Res)
    (fun Y ↦ (E Y).symm) ?_).symm
  intro X Y f
  apply Representations.hom_ext
  let X₀ := (Res₀).obj X
  let Y₀ := (Res₀).obj Y
  let f₀ := (Res₀).map f
  let α := Representations.linearMap f
  let α₀ := Representations.linearMap f₀
  let Bg := bernsteinMap D hD hDfin S hS hSfin r hP hQ X α (Representations.morphism_intertwines f)
  let Bk := bernsteinMap D hD hDfin S hS hSfin r₀ hP₀ hQ₀ X₀ α₀ (Representations.morphism_intertwines f₀)
  change (F Y).comp Bk = Bg.comp (F X)
  apply (LinearMap.cancel_right
    (bernsteinCompactGenerator_surjective D hD hDfin S hS hSfin r₀ hP₀ hQ₀ X₀)).mp
  apply TensorProduct.ext'
  intro k x
  let TkX := bernsteinTmul D hD hDfin S hS hSfin r₀ hP₀ hQ₀ X₀
  let TkY := bernsteinTmul D hD hDfin S hS hSfin r₀ hP₀ hQ₀ Y₀
  let TgX := bernsteinTmul D hD hDfin S hS hSfin r hP hQ X
  let TgY := bernsteinTmul D hD hDfin S hS hSfin r hP hQ Y
  let k₀ := θ₀ k
  change F Y (Bk (TkX k₀ x)) = Bg (F X (TkX k₀ x))
  calc
    _ = F Y (TkY k₀ (α₀ x)) := congrArg (F Y)
      (bernsteinMap_tmul D hD hDfin S hS hSfin r₀ hP₀ hQ₀ X₀ α₀ (Representations.morphism_intertwines f₀) k₀ x)
    _ = TgY (ιK k₀) (α x) := rfl
    _ = Bg (TgX (ιK k₀) x) :=
      (bernsteinMap_tmul D hD hDfin S hS hSfin r hP hQ X α (Representations.morphism_intertwines f) (ιK k₀) x).symm
    _ = _ := rfl

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse Bernstein Lie-restriction comparison preserves the compact generators. -/
theorem bernsteinLieRestrictionIso_inv_compactGenerator (f : ℛ) (x : X.V) :
    Representations.linearMap ((bernsteinLieRestrictionIso D hD hDfin S hS hSfin H r₀
        hP hP₀ hQ₀ hp hq ip iq hC hder hconj r hQ hrs).inv.app X) (T₀ (θ₀ f) x) =
      T (θ f) x := by
  change T (ιK (θ₀ f)) x = T (θ f) x
  exact congrArg (fun l ↦ T l x)
    (lieInclusion_compactTensorQuotient D hD hDfin hP hP₀ H.incl hp ip f)

set_option maxHeartbeats 750000 in
/-- The Bernstein comparison passes to every left derived degree. -/
def bernsteinDerivedLieRestrictionIso (n : ℕ)
    [EnoughProjectives (Representations.{u} Q)] [EnoughProjectives (Representations.{u} Q₀)]
    [(Res).PreservesHomology] [(Res₀).PreservesHomology]
    [(Res₀).PreservesProjectiveObjects] :
    bernsteinDerived D hD hDfin S hS hSfin r hP hQ n ⋙ Res ≅
      Res₀ ⋙ bernsteinDerived D hD hDfin S hS hSfin r₀ hP₀ hQ₀ n :=
  LeftDerived.projectionIso Ind Res Res₀
    (bernsteinLieRestrictionIso D hD hDfin S hS hSfin H r₀ hP hP₀ hQ₀
      hp hq ip iq hC hder hconj r hQ hrs) n


end ClassicalFPP.PairHecke
