import ClassicalFPP.HeckeTensorOrder
import ClassicalFPP.BernsteinTensor

noncomputable section

open WithConv
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (X : Representations.{u} Q)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "RE" => rightEnvelopingQuotient D hD hDfin P hP
local notation "RC" => rightCompactQuotient D hD hDfin P hP
local notation "RR" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ
local notation "θ" => compactTensorQuotient D hD hDfin P hP
local notation "π₀" => tensorQuotient S hS hSfin Q hQ
local notation "A₀" => action S hS hSfin hQ X
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ X.action
local notation "BInd" => bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X
local notation "inducedTensor" => bernsteinTmul D hD hDfin S hS hSfin r hP hQ X

private def bernsteinSourceAction : ℋ₀ →ₗ[ℂ] Module.End ℂ X.V where
  toFun := A₀
  map_add' := map_add A₀
  map_smul' := map_smul A₀

local notation "L" => bernsteinSourceAction S hS hSfin hQ X

set_option maxHeartbeats 900000 in
/-- An ambient enveloping multiplier on the right can be moved to the coefficient module. -/
theorem bernsteinTmul_rightEnveloping (a : ℋ) (u : U) (v : X.V) :
    inducedTensor (RE u a) v = inducedTensor a (ρ u v) := by
  let _ := X.coaction
  obtain ⟨s, hs⟩ := exists_localUnit_pairAction S hS hSfin hQ X v
  let e := CompactHecke.localUnit S hS s
  let t := π₀ (1 ⊗ₜ[ℂ] e)
  let t' := π₀ (u ⊗ₜ[ℂ] e)
  have hv : L t v = v := hs s le_rfl
  have hR : RR t (RE u a) = RR t' a := by
    have he := restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ 1 e (RE u a)
    have hu := restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ u e a
    rw [rightEnvelopingQuotient_one] at he
    exact he.trans hu.symm
  have hA : L t' v = ρ u v := by
    let F := CompactHecke.comoduleAction X.V (e : WithConv (B →ₗ[ℂ] ℂ))
    have ha : L t' v = ρ u (F v) :=
      LinearMap.congr_fun (action_tmul S hS hSfin hQ X u e) v
    have hb : L t v = ρ 1 (F v) :=
      LinearMap.congr_fun (action_tmul S hS hSfin hQ X 1 e) v
    rw [map_one, Module.End.one_apply] at hb
    exact ha.trans (congrArg (ρ u) (hb.symm.trans hv))
  change BalancedTensor.mk RR L (RE u a) v = BalancedTensor.mk RR L a (ρ u v)
  calc
    _ = BalancedTensor.mk RR L (RE u a) (L t v) := congrArg _ hv.symm
    _ = BalancedTensor.mk RR L (RR t (RE u a)) v :=
      (BalancedTensor.mk_balance RR L (RE u a) t v).symm
    _ = _ := by rw [hR, BalancedTensor.mk_balance RR L a t' v, hA]

/-- The Bernstein map from compact Hecke tensors with the original coefficients. -/
def bernsteinCompactGenerator : ℛ ⊗[ℂ] X.V →ₗ[ℂ] BInd :=
  (BalancedTensor.relations RR L).mkQ.comp (TensorProduct.map θ LinearMap.id)

@[simp] theorem bernsteinCompactGenerator_tmul (f : ℛ) (v : X.V) :
    bernsteinCompactGenerator D hD hDfin S hS hSfin r hP hQ X (f ⊗ₜ[ℂ] v) = inducedTensor (θ f) v := rfl

set_option maxHeartbeats 950000 in
/-- Compact Hecke tensors with coefficients span ordinary Bernstein induction. -/
theorem bernsteinCompactGenerator_surjective :
    Function.Surjective (bernsteinCompactGenerator D hD hDfin S hS hSfin r hP hQ X) := by
  let G := bernsteinCompactGenerator D hD hDfin S hS hSfin r hP hQ X
  let J := rightTensorQuotient D hD hDfin P hP
  let q := (BalancedTensor.relations RR L).mkQ
  let E : (U ⊗[ℂ] ℛ) ⊗[ℂ] X.V →ₗ[ℂ] ℛ ⊗[ℂ] X.V :=
    (TensorProduct.map LinearMap.id (TensorProduct.lift (ρ).toLinearMap)).comp
      ((TensorProduct.assoc ℂ ℛ U X.V).toLinearMap.comp
        ((TensorProduct.comm ℂ U ℛ).toLinearMap.rTensor X.V))
  have h : G.comp E = q.comp (TensorProduct.map J LinearMap.id) := by
    apply TensorProduct.ext'
    intro a v
    have h' : (G.comp E).comp ((TensorProduct.mk ℂ (U ⊗[ℂ] ℛ) X.V).flip v) =
        (q.comp (TensorProduct.map J LinearMap.id)).comp
          ((TensorProduct.mk ℂ (U ⊗[ℂ] ℛ) X.V).flip v) := by
      apply TensorProduct.ext'
      intro u f
      change inducedTensor (θ f) (ρ u v) = inducedTensor (J (u ⊗ₜ[ℂ] f)) v
      rw [rightTensorQuotient_tmul, bernsteinTmul_rightEnveloping]
    exact LinearMap.congr_fun h' a
  have he : Function.Surjective (q.comp (TensorProduct.map J (LinearMap.id : X.V →ₗ[ℂ] X.V))) :=
    (BalancedTensor.relations RR L).mkQ_surjective.comp
      (TensorProduct.map_surjective (rightTensorQuotient_surjective D hD hDfin P hP) Function.surjective_id)
  rw [← h] at he
  exact Function.Surjective.of_comp he

/-- The compact generators are natural in the coefficient module. -/
theorem bernsteinCompactGenerator_natural {Y : Representations.{u} Q} (f : X.V →ₗ[ℂ] Y.V)
    (hf : X.Intertwines Y f) :
    (bernsteinMap D hD hDfin S hS hSfin r hP hQ X f hf).comp
        (bernsteinCompactGenerator D hD hDfin S hS hSfin r hP hQ X) =
      (bernsteinCompactGenerator D hD hDfin S hS hSfin r hP hQ Y).comp
        (TensorProduct.map LinearMap.id f) := by
  apply TensorProduct.ext'
  intro a v
  exact bernsteinMap_tmul D hD hDfin S hS hSfin r hP hQ X f hf (θ a) v


local notation "ℬ" => (CompactHecke.algebra S : Type _)
local notation "B⋆" => WithConv (B →ₗ[ℂ] ℂ)
local notation "pull" => CompactHecke.pullback r.coordinate.toCoalgHom
local notation "J₀" => rightTensorQuotient S hS hSfin Q hQ
local notation "J" => rightTensorQuotient D hD hDfin P hP

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

set_option maxHeartbeats 1300000 in
/-- An evaluation that moves right enveloping operators to the coefficient module
is Bernstein-balanced if it respects compact balancing on compact generators. -/
theorem bernsteinEvaluation_balanced (ev : ℋ →ₗ[ℂ] X.V →ₗ[ℂ] M)
    (hU : ∀ u a x, ev (RE u a) x = ev a (ρ u x))
    (hK : letI := X.coaction
      ∀ (f : ℛ) (k : ℬ) (x : X.V),
        ev (RC (pull (k : B⋆)) (θ f)) x =
          ev (θ f) (CompactHecke.comoduleAction X.V (k : B⋆) x))
    (a : ℋ) (t : ℋ₀) (x : X.V) : ev (RR t a) x = ev a (L t x) := by
  let _ := X.coaction
  have hAR (u : U) (k : ℬ) (b : ℋ) :
      RR (J₀ (u ⊗ₜ[ℂ] k)) b = RE u (RC (pull (k : B⋆)) b) :=
    restrictionRightAction_rightTensorQuotient D hD hDfin S hS hSfin r hP hQ u k b
  have hAL (u : U) (k : ℬ) (v : X.V) :
      L (J₀ (u ⊗ₜ[ℂ] k)) v = CompactHecke.comoduleAction X.V (k : B⋆) (ρ u v) :=
    LinearMap.congr_fun (action_rightTensorQuotient S hS hSfin hQ X u k) v
  have hgen (f : ℛ) (t' : ℋ₀) (v : X.V) :
      ev (RR t' (θ f)) v = ev (θ f) (L t' v) := by
    let A : ℋ₀ →ₗ[ℂ] M := (LinearMap.applyₗ (R := ℂ) v).comp
      (ev.comp ((RR).flip (θ f)))
    let B₁ : ℋ₀ →ₗ[ℂ] M := (ev (θ f)).comp
      ((LinearMap.applyₗ (R := ℂ) v).comp L)
    have he : A.comp J₀ = B₁.comp J₀ := by
      apply TensorProduct.ext'
      intro u k
      change ev (RR (J₀ (u ⊗ₜ[ℂ] k)) (θ f)) v = ev (θ f) (L (J₀ (u ⊗ₜ[ℂ] k)) v)
      rw [hAR u k (θ f), hAL u k v, hU u (RC (pull (k : B⋆)) (θ f)) v]
      exact hK f k (ρ u v)
    obtain ⟨z, rfl⟩ := rightTensorQuotient_surjective S hS hSfin Q hQ t'
    exact LinearMap.congr_fun he z
  have hcompact (k : ℬ) (b : ℋ) (v : X.V) :
      ev (RC (pull (k : B⋆)) b) v = ev b (CompactHecke.comoduleAction X.V (k : B⋆) v) := by
    obtain ⟨z, rfl⟩ := rightTensorQuotient_surjective D hD hDfin P hP b
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
    | tmul u f =>
      rw [rightTensorQuotient_tmul D hD hDfin P hP u f]
      have he := hgen f (π₀ (u ⊗ₜ[ℂ] k)) v
      have hf := restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ u k (θ f)
      have ha := LinearMap.congr_fun (action_tmul S hS hSfin hQ X u k) v
      change L (π₀ (u ⊗ₜ[ℂ] k)) v = ρ u (CompactHecke.comoduleAction X.V (k : B⋆) v) at ha
      change RR (π₀ (u ⊗ₜ[ℂ] k)) (θ f) = RC (pull (k : B⋆)) (RE u (θ f)) at hf
      rw [hf, ha] at he
      exact he.trans (hU u (θ f) (CompactHecke.comoduleAction X.V (k : B⋆) v)).symm
  obtain ⟨z, rfl⟩ := rightTensorQuotient_surjective S hS hSfin Q hQ t
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul u k =>
    rw [hAR u k a, hAL u k x, hU u (RC (pull (k : B⋆)) a) x]
    exact hcompact k a (ρ u x)

/-- A balanced evaluation induces a linear map on ordinary Bernstein induction. -/
def bernsteinEvaluationLift (ev : ℋ →ₗ[ℂ] X.V →ₗ[ℂ] M)
    (hU : ∀ u a x, ev (RE u a) x = ev a (ρ u x))
    (hK : letI := X.coaction
      ∀ (f : ℛ) (k : ℬ) (x : X.V),
        ev (RC (pull (k : B⋆)) (θ f)) x =
          ev (θ f) (CompactHecke.comoduleAction X.V (k : B⋆) x)) :
    BInd →ₗ[ℂ] M :=
  BalancedTensor.lift RR L ev (fun a t x ↦
    bernsteinEvaluation_balanced D hD hDfin S hS hSfin r hP hQ X ev hU hK a t x)

@[simp] theorem bernsteinEvaluationLift_tmul (ev : ℋ →ₗ[ℂ] X.V →ₗ[ℂ] M)
    (hU : ∀ u a x, ev (RE u a) x = ev a (ρ u x))
    (hK : letI := X.coaction
      ∀ (f : ℛ) (k : ℬ) (x : X.V),
        ev (RC (pull (k : B⋆)) (θ f)) x =
          ev (θ f) (CompactHecke.comoduleAction X.V (k : B⋆) x))
    (a : ℋ) (x : X.V) :
    bernsteinEvaluationLift D hD hDfin S hS hSfin r hP hQ X ev hU hK
      (inducedTensor a x) = ev a x := rfl


end ClassicalFPP.PairHecke
