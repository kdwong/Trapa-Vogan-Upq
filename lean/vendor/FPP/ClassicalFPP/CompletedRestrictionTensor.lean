import ClassicalFPP.RegularCompletionRestriction
import ClassicalFPP.PairRestrictedDualRestriction
import ClassicalFPP.BernsteinAdjunction
import ClassicalFPP.PairTensorAdjunction

noncomputable section
open scoped TensorProduct

namespace ClassicalFPP
variable {U W : Type*} [AddCommGroup U] [Module ℂ U]
  [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W]

private abbrev tensorEvaluation :
    W ⊗[ℂ] Module.Dual ℂ U ≃ₗ[ℂ] (U →ₗ[ℂ] W) :=
  (TensorProduct.comm ℂ W (Module.Dual ℂ U)).trans (dualTensorHomEquiv ℂ U W)

private theorem tensorEvaluation_tmul (w : W) (φ : Module.Dual ℂ U) (u : U) :
    tensorEvaluation (w ⊗ₜ[ℂ] φ) u = φ u • w := by
  simp [tensorEvaluation, dualTensorHom_apply]

variable {W' : Type*} [AddCommGroup W'] [Module ℂ W']

/-- Tensor evaluation intertwines an operator and the transpose of a second operator. -/
private theorem tensorEvaluation_map (a : W →ₗ[ℂ] W') (b : Module.End ℂ U)
    (z : W ⊗[ℂ] Module.Dual ℂ U) (u : U) :
    tensorEvaluation (TensorProduct.map a b.dualMap z) u =
      a (tensorEvaluation z (b u)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul w φ =>
    simp only [TensorProduct.map_tmul, tensorEvaluation_tmul,
      LinearMap.dualMap_apply, map_smul]

/-- Tensor evaluation satisfies the diagonal infinitesimal Leibniz identity. -/
private theorem tensorEvaluation_lie (a : Module.End ℂ W) (b : Module.End ℂ U)
    (z : W ⊗[ℂ] Module.Dual ℂ U) (u : U) :
    tensorEvaluation
        (((TensorProduct.map a LinearMap.id +
          TensorProduct.map LinearMap.id (-b.dualMap)) :
          Module.End ℂ (W ⊗[ℂ] Module.Dual ℂ U)) z) u =
      a (tensorEvaluation z u) - tensorEvaluation z (b u) := by
  generalize hd : ((TensorProduct.map a LinearMap.id +
    TensorProduct.map LinearMap.id (-b.dualMap)) :
    Module.End ℂ (W ⊗[ℂ] Module.Dual ℂ U)) = d
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, sub_zero]
  | add z w hz hw =>
    simp only [map_add, LinearMap.add_apply, hz, hw]
    abel
  | tmul w φ =>
    rw [← hd]
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      map_add, tensorEvaluation_tmul, LinearMap.neg_apply,
      LinearMap.dualMap_apply, map_smul, neg_smul, sub_eq_add_neg]

/-- Evaluation is equivariant when the two finite-dimensional operators are inverse. -/
private theorem tensorEvaluation_inverse (a : Module.End ℂ W) (b c : Module.End ℂ U)
    (hcb : ∀ u, c (b u) = u) (z : W ⊗[ℂ] Module.Dual ℂ U) (u : U) :
    tensorEvaluation (TensorProduct.map a c.dualMap z) (b u) =
      a (tensorEvaluation z u) :=
  (tensorEvaluation_map a c z (b u)).trans (congrArg (fun v ↦ a (tensorEvaluation z v)) (hcb u))

private theorem tensorEvaluation_rTensor (a : W →ₗ[ℂ] W')
    (z : W ⊗[ℂ] Module.Dual ℂ U) (u : U) :
    tensorEvaluation (a.rTensor (Module.Dual ℂ U) z) u =
      a (tensorEvaluation z u) := by
  simpa only [LinearMap.dualMap_id, LinearMap.id_apply, LinearMap.rTensor_def] using
    tensorEvaluation_map a (LinearMap.id : Module.End ℂ U) z u

end ClassicalFPP

noncomputable section
open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.PairHecke
universe u
variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hC : AlgebraicPointsSeparate C)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (X : Representations.{u} P)

local notation "Y" => CategoryTheory.Functor.obj
  (Representations.tensorRight (Representations.finiteDualModule hC T) hC) X
local notation "Θ" => regularCompletionTensorDualEquiv D hD hfin i₀ h₀ hP hC T X
local notation "W" => RegularCompletion D hD hfin hP X ⊗[ℂ] Module.Dual ℂ T.V

set_option maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
theorem regularCompletionTensorDualEquiv_atPoint (p : WithConv (C →ₐ[ℂ] ℂ))
    (F : RegularCompletion D hD hfin hP (Y)) :
    (Θ) (regularCompletionAtPoint D hD hfin hP (Y) p F) =
      TensorProduct.map (regularCompletionAtPoint D hD hfin hP X p)
        (atPoint p.ofConv (finiteDual T.coaction hC)) ((Θ) F) := by
  apply (Θ).symm.injective
  simpa only [LinearEquiv.symm_apply_apply] using
    (regularCompletionTensorDualEquiv_symm_atPoint D hD hfin i₀ h₀ hP hC T X p ((Θ) F)).symm

set_option maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
theorem regularCompletionTensorDualEquiv_lie (x : g)
    (F : RegularCompletion D hD hfin hP (Y)) :
    (Θ) (regularCompletionEnvelopingAction D hD hfin hP (Y)
        (UniversalEnvelopingAlgebra.ι ℂ x) F) =
      (((TensorProduct.map
          (regularCompletionEnvelopingAction D hD hfin hP X
            (UniversalEnvelopingAlgebra.ι ℂ x)) LinearMap.id +
        TensorProduct.map LinearMap.id ((Representations.finiteDualModule hC T).action x)) :
        Module.End ℂ W) ((Θ) F)) := by
  apply (Θ).symm.injective
  simpa only [LinearEquiv.symm_apply_apply] using
    (regularCompletionTensorDualEquiv_symm_lie D hD hfin i₀ h₀ hP hC T X x ((Θ) F)).symm

end ClassicalFPP.PairHecke

noncomputable section
open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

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
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (X : Representations.{u} P)

local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "π₀" => tensorQuotient S hS hSfin Q hQ
local notation "RR" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ
local notation "A" => completedHomAction D hD hDfin S hS hSfin r hP hQ X
local notation "RX" => completedRestriction D hD hDfin S hS hSfin r hP hQ X
local notation "pull" => CompactHecke.pullback r.coordinate.toCoalgHom
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "B⋆" => WithConv (B →ₗ[ℂ] ℂ)


attribute [local irreducible] action regularCompletionCompactAction

variable (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (hC : ClassicalFPP.RationalComodule.AlgebraicPointsSeparate C)
  (hB : ClassicalFPP.RationalComodule.AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "Tᵛ" => Representations.finiteDualModule hC T
local notation "T₀" => Representations.restrictCompact r T
local instance restrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "T₀ᵛ" => Representations.finiteDualModule hB (T₀)
local notation "Y" => CategoryTheory.Functor.obj (Representations.tensorRight (Tᵛ) hC) X
local notation "V" => CategoryTheory.Functor.obj (Representations.tensorRight (T₀ᵛ) hB) (RX)
local notation "ιX" => completedRestrictionInclusion D hD hDfin S hS hSfin r hP hQ X
local notation "Ψ" => LinearEquiv.symm (regularCompletionTensorDualEquiv D hD hDfin i₀ h₀ hP hC T X)

/-- The inverse full tensor comparison, restricted on its source to the local part. -/
def completedRestrictionTensorInverseFull :
    (V).V →ₗ[ℂ] RegularCompletion D hD hDfin hP (Y) :=
  (Ψ).toLinearMap.comp ((ιX).rTensor (Module.Dual ℂ T.V))

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison on local source vectors intertwines smaller algebraic points. -/
theorem completedRestrictionTensorInverseFull_atPoint (p : B →ₐ[ℂ] ℂ) (z : (V).V) :
    completedRestrictionTensorInverseFull D hD hDfin S hS hSfin r hP hQ X
        i₀ h₀ hC hB T (atPoint p (V).coaction z) =
      regularCompletionCompactAction (P := P) D hD hDfin hP (Y)
        (pull (toConv p.toLinearMap))
        (completedRestrictionTensorInverseFull D hD hDfin S hS hSfin r hP hQ X
          i₀ h₀ hC hB T z) := by
  let p' : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  let q : WithConv (C →ₐ[ℂ] ℂ) := Representations.restrictCompactPoints r p'
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v φ =>
    have hv := completedRestrictionInclusion_convolution
      D hD hDfin S hS hSfin r hP hQ X (toConv p.toLinearMap) v
    change (ιX) (atPoint p (RX).coaction v) =
      regularCompletionAtPoint D hD hDfin hP X q ((ιX) v) at hv
    have hφ : atPoint p (T₀ᵛ).coaction φ =
        atPoint q.ofConv (ClassicalFPP.RationalComodule.finiteDual T.coaction hC) φ := by
      apply LinearMap.ext
      intro t
      have ht := Representations.restrictCompact_atPoint r T (p'⁻¹).ofConv t
      change atPoint (p'⁻¹).ofConv (T₀).coaction t =
        atPoint ((Representations.restrictCompactPoints r) (p'⁻¹)).ofConv T.coaction t at ht
      rw [map_inv] at ht
      exact (Representations.finiteDualModule_atPoint hB (T₀) p' φ t).trans
        ((congrArg (show Module.Dual ℂ T.V from φ) ht).trans (finiteDual_atPoint T.coaction hC q φ t).symm)
    have hz := Representations.tensorProduct_atPoint hB (RX) (T₀ᵛ) p v φ
    change (Ψ) (((ιX).rTensor (Module.Dual ℂ T.V)) (atPoint p (V).coaction (v ⊗ₜ[ℂ] φ))) =
      regularCompletionAtPoint D hD hDfin hP (Y) q ((Ψ) ((ιX) v ⊗ₜ[ℂ] φ))
    have h₁ := (congrArg
      (TensorProduct.map (ιX) (LinearMap.id : Module.End ℂ (Module.Dual ℂ T.V))) hz).trans
        (TensorProduct.map_tmul (ιX) (LinearMap.id : Module.End ℂ (Module.Dual ℂ T.V))
          (atPoint p (RX).coaction v) (atPoint p (T₀ᵛ).coaction φ))
    have h₂ := congrArg₂
      (fun (F : RegularCompletion D hD hDfin hP X) (ψ : Module.Dual ℂ T.V) ↦ F ⊗ₜ[ℂ] ψ)
      hv hφ
    have htransport := congrArg (Ψ) (h₁.trans h₂)
    have hm := TensorProduct.map_tmul
      (regularCompletionAtPoint D hD hDfin hP X q)
      (atPoint q.ofConv (ClassicalFPP.RationalComodule.finiteDual T.coaction hC)) ((ιX) v) φ
    exact htransport.trans ((congrArg (Ψ) hm).symm.trans
      (regularCompletionTensorDualEquiv_symm_atPoint D hD hDfin i₀ h₀ hP hC T X q
        ((ιX) v ⊗ₜ[ℂ] φ)))


local notation "L" => completedRestrictionTensorInverseFull
  D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T
local notation "AY" => completedHomAction D hD hDfin S hS hSfin r hP hQ (Y)
local notation "e₀" => fun t ↦ π₀ (1 ⊗ₜ[ℂ] CompactHecke.localUnit S hS t)

/-- The inverse comparison intertwines every smaller convolution functional. -/
theorem completedRestrictionTensorInverseFull_convolution :
    letI := (V).coaction
    ∀ (f : B⋆) (z : (V).V),
      L (CompactHecke.comoduleAction (V).V f z) =
        regularCompletionCompactAction (P := P) D hD hDfin hP (Y) (pull f) (L z) :=
  regularCompletion_point_intertwines_convolution (P := P) D hD hDfin i₀ h₀ hP
    r.coordinate.toCoalgHom hB (Y) (V).coaction (L)
    (completedRestrictionTensorInverseFull_atPoint
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T)

set_option maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison carries local tensor vectors into local completion vectors. -/
theorem completedRestrictionTensorInverseFull_mem (z : (V).V) :
    L z ∈ BalancedTensor.localVectors (AY) (e₀) := by
  let _ := (V).coaction
  have eu := exists_localUnit_pairAction S hS hSfin hQ (V) z
  let s := eu.choose
  have hs := eu.choose_spec
  refine ⟨s, fun t ht ↦ ?_⟩
  let k := CompactHecke.localUnit S hS t
  calc
    (AY) (e₀ t) (L z) =
        regularCompletionCompactAction (P := P) D hD hDfin hP (Y) (pull (k : B⋆)) (L z) :=
      completedHomAction_compact D hD hDfin S hS hSfin r hP hQ (Y) k (L z)
    _ = L (CompactHecke.comoduleAction (V).V (k : B⋆) z) :=
      (completedRestrictionTensorInverseFull_convolution
        D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T (k : B⋆) z).symm
    _ = L z := congrArg (L)
      ((pairAction_compact_apply S hS hSfin hQ (V) k z).symm.trans (hs t ht))

/-- The inverse tensor comparison takes values in completed restriction. -/
def completedRestrictionTensorInverseLinear :
    (V).V →ₗ[ℂ] (completedRestriction D hD hDfin S hS hSfin r hP hQ (Y)).V :=
  (L).codRestrict (BalancedTensor.localVectors (AY) (e₀))
    (completedRestrictionTensorInverseFull_mem
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T)


theorem completedRestrictionTensorInverseFull_tmul (v : (RX).V) (φ : Module.Dual ℂ T.V) :
    L (v ⊗ₜ[ℂ] φ) = (Ψ) ((ιX) v ⊗ₜ[ℂ] φ) := by
  change (Ψ) (TensorProduct.map (ιX) LinearMap.id (v ⊗ₜ[ℂ] φ)) = _
  exact congrArg (Ψ) (TensorProduct.map_tmul (ιX) LinearMap.id v φ)

set_option maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison intertwines the ambient Lie actions on local source vectors. -/
theorem completedRestrictionTensorInverseFull_lie (x : g) (z : (V).V) :
    L ((V).action x z) =
      regularCompletionEnvelopingAction (P := P) D hD hDfin hP (Y)
        (UniversalEnvelopingAlgebra.ι ℂ x) (L z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v φ =>
    have hd := Representations.tensorProduct_action_tmul (RX) (T₀ᵛ) hB x v φ
    have hx := completedRestrictionInclusion_lie D hD hDfin S hS hSfin r hP hQ X x v
    have hφ : (T₀ᵛ).action x φ = (Tᵛ).action x φ := rfl
    have h₁ := (completedRestrictionTensorInverseFull_tmul
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T ((RX).action x v) φ).trans
      (congrArg (fun F : RegularCompletion D hD hDfin hP X ↦ (Ψ) (F ⊗ₜ[ℂ] φ)) hx)
    have h₂ := (completedRestrictionTensorInverseFull_tmul
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T v ((T₀ᵛ).action x φ)).trans
      (congrArg (fun ψ : Module.Dual ℂ T.V ↦ (Ψ) ((ιX) v ⊗ₜ[ℂ] ψ)) hφ)
    let a : RegularCompletion D hD hDfin hP X ⊗[ℂ] Module.Dual ℂ T.V :=
      regularCompletionEnvelopingAction (P := P) D hD hDfin hP X
        (UniversalEnvelopingAlgebra.ι ℂ x) ((ιX) v) ⊗ₜ[ℂ] φ
    let b : RegularCompletion D hD hDfin hP X ⊗[ℂ] Module.Dual ℂ T.V :=
      (ιX) v ⊗ₜ[ℂ] (Tᵛ).action x φ
    have hsum : L ((RX).action x v ⊗ₜ[ℂ] φ) +
        L (v ⊗ₜ[ℂ] (T₀ᵛ).action x φ) = (Ψ) (a + b) :=
      (congrArg₂ (fun z w ↦ z + w) h₁ h₂).trans ((Ψ).map_add a b).symm
    have hl := (congrArg (L) hd).trans
      (((L).map_add ((RX).action x v ⊗ₜ[ℂ] φ)
        (v ⊗ₜ[ℂ] (T₀ᵛ).action x φ)).trans hsum)
    exact hl.trans
      ((regularCompletionTensorDualEquiv_symm_lie_tmul D hD hDfin i₀ h₀ hP hC T X x ((ιX) v) φ).trans
        (congrArg (regularCompletionEnvelopingAction (P := P) D hD hDfin hP (Y)
          (UniversalEnvelopingAlgebra.ι ℂ x))
          (completedRestrictionTensorInverseFull_tmul
            D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T v φ).symm))

local notation "RY" => completedRestriction D hD hDfin S hS hSfin r hP hQ (Y)
local notation "ιY" => completedRestrictionInclusion D hD hDfin S hS hSfin r hP hQ (Y)
local notation "L₀" => completedRestrictionTensorInverseLinear
  D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T

set_option maxHeartbeats 220000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse tensor comparison is a homomorphism of algebraic joint modules. -/
def completedRestrictionTensorInverse : (V) ⟶ (RY) := by
  refine Representations.ofMap (L₀) ⟨?_, ?_⟩
  · intro x z
    apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ (Y)
    exact (completedRestrictionTensorInverseFull_lie
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T x z).trans
      (completedRestrictionInclusion_lie D hD hDfin S hS hSfin r hP hQ (Y) x ((L₀) z)).symm
  · symm
    apply ClassicalFPP.RationalComodule.colinear_of_algebraicPoints hB
    intro p z
    apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ (Y)
    have ht := completedRestrictionInclusion_convolution
      D hD hDfin S hS hSfin r hP hQ (Y) (toConv p.toLinearMap) ((L₀) z)
    exact (completedRestrictionTensorInverseFull_atPoint
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T p z).trans ht.symm


local notation "Θ" => regularCompletionTensorDualEquiv D hD hDfin i₀ h₀ hP hC T X
local notation "E" => tensorEvaluation (U := T.V)
  (W := RegularCompletion D hD hDfin hP X)
local notation "W" => CategoryTheory.Functor.obj (Representations.tensorRight (T₀) hB) (RY)

/-- Evaluation of the full comparison on a finite-dimensional argument. -/
def completedRestrictionTensorForwardEvaluationFull :
    (W).V →ₗ[ℂ] RegularCompletion D hD hDfin hP X :=
  TensorProduct.lift (((E).toLinearMap.comp (Θ).toLinearMap).comp (ιY))

local notation "J" => completedRestrictionTensorForwardEvaluationFull
  D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T

theorem completedRestrictionTensorForwardEvaluationFull_tmul (v : (RY).V) (t : T.V) :
    J (v ⊗ₜ[ℂ] t) = (E) ((Θ) ((ιY) v)) t := by
  exact TensorProduct.lift.tmul
    (f' := ((E).toLinearMap.comp (Θ).toLinearMap).comp (ιY)) v t

private theorem completionTensorEvaluation_atPoint (q : WithConv (C →ₐ[ℂ] ℂ))
    (z : RegularCompletion D hD hDfin hP X ⊗[ℂ] Module.Dual ℂ T.V) (t : T.V) :
    (E) (TensorProduct.map (regularCompletionAtPoint D hD hDfin hP X q)
        (atPoint q.ofConv (finiteDual T.coaction hC)) z) (atPoint q.ofConv T.coaction t) =
      regularCompletionAtPoint D hD hDfin hP X q ((E) z t) := by
  have hd : atPoint q.ofConv (finiteDual T.coaction hC) =
      (atPoint (q⁻¹).ofConv T.coaction).dualMap := by
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro u
    exact finiteDual_atPoint T.coaction hC q φ u
  have hi : ∀ u : T.V,
      atPoint (q⁻¹).ofConv T.coaction (atPoint q.ofConv T.coaction u) = u := by
    intro u
    rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  have he := tensorEvaluation_inverse (regularCompletionAtPoint D hD hDfin hP X q)
    (atPoint q.ofConv T.coaction) (atPoint (q⁻¹).ofConv T.coaction) hi z t
  exact (congrArg
    (fun a : Module.End ℂ (Module.Dual ℂ T.V) ↦
      (E) (TensorProduct.map (regularCompletionAtPoint D hD hDfin hP X q) a z)
        (atPoint q.ofConv T.coaction t)) hd).trans he

set_option maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the forward comparison intertwines the smaller algebraic points. -/
theorem completedRestrictionTensorForwardEvaluationFull_atPoint
    (p : B →ₐ[ℂ] ℂ) (z : (W).V) :
    J (atPoint p (W).coaction z) =
      regularCompletionCompactAction (P := P) D hD hDfin hP X
        (pull (toConv p.toLinearMap)) (J z) := by
  let p' : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  let q : WithConv (C →ₐ[ℂ] ℂ) := Representations.restrictCompactPoints r p'
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v t =>
    have hv := completedRestrictionInclusion_convolution
      D hD hDfin S hS hSfin r hP hQ (Y) (toConv p.toLinearMap) v
    change (ιY) (atPoint p (RY).coaction v) =
      regularCompletionAtPoint D hD hDfin hP (Y) q ((ιY) v) at hv
    have ht := Representations.restrictCompact_atPoint r T p t
    change atPoint p (T₀).coaction t = atPoint q.ofConv T.coaction t at ht
    have h₁ := congrArg (J) (Representations.tensorProduct_atPoint hB (RY) (T₀) p v t)
    have h₂ := completedRestrictionTensorForwardEvaluationFull_tmul
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T
      (atPoint p (RY).coaction v) (atPoint p (T₀).coaction t)
    have h₃ := congrArg₂
      (fun (F : RegularCompletion D hD hDfin hP (Y)) (u : T.V) ↦ (E) ((Θ) F) u)
      hv ht
    have h₄ := congrArg
      (fun w : RegularCompletion D hD hDfin hP X ⊗[ℂ] Module.Dual ℂ T.V ↦
        (E) w (atPoint q.ofConv T.coaction t))
      (regularCompletionTensorDualEquiv_atPoint D hD hDfin i₀ h₀ hP hC T X q ((ιY) v))
    have h₅ := completionTensorEvaluation_atPoint
      (D := D) (hD := hD) (hDfin := hDfin) (hP := hP) (X := X) (hC := hC) (T := T)
      q ((Θ) ((ιY) v)) t
    have h₆ := congrArg (regularCompletionAtPoint D hD hDfin hP X q)
      (completedRestrictionTensorForwardEvaluationFull_tmul
        D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T v t).symm
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆))))


private theorem completionTensorEvaluation_lie (x : g)
    (z : RegularCompletion D hD hDfin hP X ⊗[ℂ] Module.Dual ℂ T.V) (t : T.V) :
    (E) (((TensorProduct.map
            (regularCompletionEnvelopingAction D hD hDfin hP X (UniversalEnvelopingAlgebra.ι ℂ x))
            LinearMap.id +
          TensorProduct.map LinearMap.id ((Tᵛ).action x)) :
          Module.End ℂ (RegularCompletion D hD hDfin hP X ⊗[ℂ] Module.Dual ℂ T.V)) z) t +
      (E) z (T.action x t) =
      regularCompletionEnvelopingAction D hD hDfin hP X (UniversalEnvelopingAlgebra.ι ℂ x) ((E) z t) := by
  let a := regularCompletionEnvelopingAction D hD hDfin hP X (UniversalEnvelopingAlgebra.ι ℂ x)
  let b := T.action x
  have hd : (Tᵛ).action x = -b.dualMap := by
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro u
    exact Representations.finiteDualModule_action_apply hC T x φ u
  have he := (eq_sub_iff_add_eq).mp (tensorEvaluation_lie a b z t)
  exact (congrArg
    (fun k : Module.End ℂ (Module.Dual ℂ T.V) ↦
      (E) (((TensorProduct.map a (LinearMap.id : Module.End ℂ (Module.Dual ℂ T.V)) +
          TensorProduct.map LinearMap.id k) :
        Module.End ℂ (RegularCompletion D hD hDfin hP X ⊗[ℂ] Module.Dual ℂ T.V)) z) t +
          (E) z (b t)) hd).trans he

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the forward comparison intertwines the ambient Lie action. -/
theorem completedRestrictionTensorForwardEvaluationFull_lie (x : g) (z : (W).V) :
    J ((W).action x z) =
      regularCompletionEnvelopingAction D hD hDfin hP X (UniversalEnvelopingAlgebra.ι ℂ x) (J z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v t =>
    have hs := Representations.tensorProduct_action_tmul (RY) (T₀) hB x v t
    have hx := completedRestrictionInclusion_lie D hD hDfin S hS hSfin r hP hQ (Y) x v
    have hact := regularCompletionTensorDualEquiv_lie D hD hDfin i₀ h₀ hP hC T X x ((ιY) v)
    have h₁ := completedRestrictionTensorForwardEvaluationFull_tmul
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T ((RY).action x v) t
    have h₂ := (congrArg
      (fun F : RegularCompletion D hD hDfin hP (Y) ↦ (E) ((Θ) F) t) hx).trans
      (congrArg
        (fun w : RegularCompletion D hD hDfin hP X ⊗[ℂ] Module.Dual ℂ T.V ↦ (E) w t) hact)
    have ht : (T₀).action x t = T.action x t := rfl
    have h₃ := (completedRestrictionTensorForwardEvaluationFull_tmul
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T v ((T₀).action x t)).trans
      (congrArg ((E) ((Θ) ((ιY) v))) ht)
    have h₄ := completionTensorEvaluation_lie
      (D := D) (hD := hD) (hDfin := hDfin) (hP := hP) (X := X) (hC := hC) (T := T)
      x ((Θ) ((ιY) v)) t
    have h₅ := congrArg
      (regularCompletionEnvelopingAction D hD hDfin hP X (UniversalEnvelopingAlgebra.ι ℂ x))
      (completedRestrictionTensorForwardEvaluationFull_tmul
        D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T v t).symm
    exact (congrArg (J) hs).trans
      (((J).map_add ((RY).action x v ⊗ₜ[ℂ] t) (v ⊗ₜ[ℂ] (T₀).action x t)).trans
        ((congrArg₂ (fun a b ↦ a + b) (h₁.trans h₂) h₃).trans (h₄.trans h₅)))

/-- The forward evaluation intertwines all smaller convolution functionals. -/
theorem completedRestrictionTensorForwardEvaluationFull_convolution :
    letI := (W).coaction
    ∀ (f : B⋆) (z : (W).V),
      J (CompactHecke.comoduleAction (W).V f z) =
        regularCompletionCompactAction (P := P) D hD hDfin hP X (pull f) (J z) :=
  regularCompletion_point_intertwines_convolution (P := P) D hD hDfin i₀ h₀ hP
    r.coordinate.toCoalgHom hB X (W).coaction (J)
    (completedRestrictionTensorForwardEvaluationFull_atPoint
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T)

set_option maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
theorem completedRestrictionTensorForwardEvaluationFull_mem (z : (W).V) :
    J z ∈ BalancedTensor.localVectors (A) (e₀) := by
  let _ := (W).coaction
  have eu := exists_localUnit_pairAction S hS hSfin hQ (W) z
  let s := eu.choose
  have hs := eu.choose_spec
  refine ⟨s, fun t ht ↦ ?_⟩
  let k := CompactHecke.localUnit S hS t
  calc
    (A) (e₀ t) (J z) =
        regularCompletionCompactAction (P := P) D hD hDfin hP X (pull (k : B⋆)) (J z) :=
      completedHomAction_compact D hD hDfin S hS hSfin r hP hQ X k (J z)
    _ = J (CompactHecke.comoduleAction (W).V (k : B⋆) z) :=
      (completedRestrictionTensorForwardEvaluationFull_convolution
        D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T (k : B⋆) z).symm
    _ = J z := congrArg (J)
      ((pairAction_compact_apply S hS hSfin hQ (W) k z).symm.trans (hs t ht))

private def completedRestrictionTensorForwardEvaluationLinear : (W).V →ₗ[ℂ] (RX).V :=
  (J).codRestrict (BalancedTensor.localVectors (A) (e₀))
    (completedRestrictionTensorForwardEvaluationFull_mem
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T)

local notation "J₀" => completedRestrictionTensorForwardEvaluationLinear
  D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T

set_option maxHeartbeats 220000 in
set_option backward.isDefEq.respectTransparency false in
/-- Forward evaluation is a homomorphism of algebraic joint modules. -/
def completedRestrictionTensorForwardEvaluation : (W) ⟶ (RX) := by
  refine Representations.ofMap (J₀) ⟨?_, ?_⟩
  · intro x z
    apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ X
    exact (completedRestrictionTensorForwardEvaluationFull_lie
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T x z).trans
      (completedRestrictionInclusion_lie D hD hDfin S hS hSfin r hP hQ X x ((J₀) z)).symm
  · symm
    apply colinear_of_algebraicPoints hB
    intro p z
    apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ X
    have ht := completedRestrictionInclusion_convolution
      D hD hDfin S hS hSfin r hP hQ X (toConv p.toLinearMap) ((J₀) z)
    exact (completedRestrictionTensorForwardEvaluationFull_atPoint
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T p z).trans ht.symm

/-- Tensor-Hom transposition of forward evaluation. -/
def completedRestrictionTensorForward : (RY) ⟶ (V) :=
  Representations.tensorDualHomLinearEquiv hB (T₀) (RY) (RX)
    (completedRestrictionTensorForwardEvaluation D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T)


local notation "Fwd" => completedRestrictionTensorForward
  D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T
local notation "Inv" => completedRestrictionTensorInverse
  D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T
local notation "jT" => TensorProduct.map (ιX) (LinearMap.id : Module.End ℂ (Module.Dual ℂ T.V))

/-- The forward pair map is the full tensor comparison on the containing completions. -/
theorem completedRestrictionTensorForward_underlying (v : (RY).V) :
    jT (Representations.linearMap (Fwd) v) = (Θ) ((ιY) v) := by
  apply (E).injective
  apply LinearMap.ext
  intro t
  have he := Representations.tensorDualHomLinearEquiv_apply_eval hB (T₀)
    (completedRestrictionTensorForwardEvaluation
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T) v t
  exact (tensorEvaluation_rTensor (ιX) (Representations.linearMap (Fwd) v) t).trans
    ((congrArg (ιX) he).trans
      (completedRestrictionTensorForwardEvaluationFull_tmul
        D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T v t))

theorem completedRestrictionTensorInverse_underlying (z : (V).V) :
    (ιY) (Representations.linearMap (Inv) z) = (Ψ) (jT z) := rfl

theorem completedRestrictionTensor_right_inv (v : (RY).V) :
    Representations.linearMap (Inv) (Representations.linearMap (Fwd) v) = v := by
  apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ (Y)
  exact (completedRestrictionTensorInverse_underlying
    D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T (Representations.linearMap (Fwd) v)).trans
    ((congrArg (Ψ) (completedRestrictionTensorForward_underlying
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T v)).trans
        ((Θ).symm_apply_apply ((ιY) v)))

theorem completedRestrictionTensor_left_inv (z : (V).V) :
    Representations.linearMap (Fwd) (Representations.linearMap (Inv) z) = z := by
  have hi : Function.Injective (jT) :=
    Module.Flat.rTensor_preserves_injective_linearMap (ιX)
      (completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ X)
  apply hi
  exact (completedRestrictionTensorForward_underlying
    D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T (Representations.linearMap (Inv) z)).trans
    ((congrArg (Θ) (completedRestrictionTensorInverse_underlying
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T z)).trans
        ((Θ).apply_symm_apply (jT z)))

/-- Completed restriction commutes with tensoring by a finite contragredient. -/
def completedRestrictionTensorDualIso : (RY) ≅ (V) where
  hom := Fwd
  inv := Inv
  hom_inv_id := by
    apply Representations.hom_ext
    apply LinearMap.ext
    intro v
    exact completedRestrictionTensor_right_inv D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T v
  inv_hom_id := by
    apply Representations.hom_ext
    apply LinearMap.ext
    intro z
    exact completedRestrictionTensor_left_inv D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T z


local notation "iK" => compactInclusion D hD hDfin P hP
local notation "density" => CompactHecke.regularDensityEquiv D hD hDfin i₀ h₀

/-- The local inverse comparison retains the matrix-coefficient density formula. -/
theorem completedRestrictionTensorInverse_density
    (v : (RX).V) (φ : Module.Dual ℂ T.V) (a : C) (t : T.V) :
    letI := T.coaction
    Representations.tensorDualEval hC T X
        (((ιY) (Representations.linearMap (Inv) (v ⊗ₜ[ℂ] φ))).val (iK (density a))) t =
      ((ιX) v).val (iK (density (a * matrixCoefficient (C := C) φ t))) := by
  let _ := T.coaction
  have hi : (ιY) (Representations.linearMap (Inv) (v ⊗ₜ[ℂ] φ)) =
      (Ψ) ((ιX) v ⊗ₜ[ℂ] φ) :=
    completedRestrictionTensorInverseFull_tmul D hD hDfin S hS hSfin r hP hQ X
      i₀ h₀ hC hB T v φ
  exact (congrArg
    (fun F : RegularCompletion D hD hDfin hP (Y) ↦
      Representations.tensorDualEval hC T X (F.val (iK (density a))) t) hi).trans
    (regularCompletionTensorDualEquiv_symm_tmul_eval
      D hD hDfin i₀ h₀ hP hC T X ((ιX) v) φ a t)


local notation "Res" => completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ
local notation "G" => Representations.tensorRight (Tᵛ) hC
local notation "G₀" => Representations.tensorRight (T₀ᵛ) hB

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse tensor comparison is natural in the ambient coefficient. -/
theorem completedRestrictionTensorInverse_naturality {X' : Representations.{u} P} (f : X ⟶ X') :
    (G₀).map ((Res).map f) ≫
        completedRestrictionTensorInverse D hD hDfin S hS hSfin r hP hQ X' i₀ h₀ hC hB T =
      (Inv) ≫ (Res).map ((G).map f) := by
  let _ := T.coaction
  apply Representations.hom_ext
  refine TensorProduct.ext' (fun (v : (RX).V) (φ : Module.Dual ℂ T.V) ↦ ?_)
  let w := Representations.linearMap ((Res).map f) v
  let z := Representations.linearMap (Inv) (v ⊗ₜ[ℂ] φ)
  let incl' := completedRestrictionInclusion D hD hDfin S hS hSfin r hP hQ ((G).obj X')
  let Fleft : RegularCompletion D hD hDfin hP ((G).obj X') :=
    incl' (Representations.linearMap
      (completedRestrictionTensorInverse D hD hDfin S hS hSfin r hP hQ X' i₀ h₀ hC hB T)
        (w ⊗ₜ[ℂ] φ))
  let Fright : RegularCompletion D hD hDfin hP ((G).obj X') :=
    incl' (Representations.linearMap ((Res).map ((G).map f)) z)
  apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ ((G).obj X')
  change Fleft = Fright
  apply (regularCompactRestrictionEquiv D hD hDfin hP ((G).obj X')).injective
  apply Subtype.ext
  apply LinearMap.ext
  intro k
  apply (Representations.tensorDualEval hC T X').injective
  apply LinearMap.ext
  intro t
  let a := (density).symm k
  have ha : density a = k := (density).apply_symm_apply k
  let ev' := Representations.tensorDualEval hC T X'
  have hL₀ := congrArg (fun y : ((G).obj X').V ↦ ev' y t)
    (regularCompactRestrictionEquiv_apply D hD hDfin hP ((G).obj X') Fleft k)
  have hR₀ := congrArg (fun y : ((G).obj X').V ↦ ev' y t)
    (regularCompactRestrictionEquiv_apply D hD hDfin hP ((G).obj X') Fright k)
  have hLk := congrArg (fun b : CompactHecke.algebra D ↦ ev' (Fleft.val (iK b)) t) ha
  have hRk := congrArg (fun b : CompactHecke.algebra D ↦ ev' (Fright.val (iK b)) t) ha
  have hLd := completedRestrictionTensorInverse_density
    D hD hDfin S hS hSfin r hP hQ X' i₀ h₀ hC hB T w φ a t
  have hRd := completedRestrictionTensorInverse_density
    D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB T v φ a t
  have hw := completedRestrictionFunctor_map_apply D hD hDfin S hS hSfin r hP hQ f v
    (iK (density (a * matrixCoefficient (C := C) φ t)))
  have hm := completedRestrictionFunctor_map_apply D hD hDfin S hS hSfin r hP hQ
    ((G).map f) z (iK (density a))
  have hr : ev' (Fright.val (iK (density a))) t =
      Representations.linearMap f (Representations.tensorDualEval hC T X (z.val.val (iK (density a))) t) :=
    (congrArg (fun y : ((G).obj X').V ↦ ev' y t) hm).trans
      (tensorEvaluation_rTensor (Representations.linearMap f) (z.val.val (iK (density a))) t)
  have hd : ev' (Fleft.val (iK (density a))) t =
      ev' (Fright.val (iK (density a))) t :=
    hLd.trans (hw.trans ((congrArg (Representations.linearMap f) hRd).symm.trans hr.symm))
  exact hL₀.trans (hLk.symm.trans (hd.trans (hRk.trans hR₀.symm)))

/-- The tensor identity for completed restriction, natural in the ambient module. -/
def completedRestrictionTensorDualNatIso : (G) ⋙ (Res) ≅ (Res) ⋙ (G₀) :=
  (NatIso.ofComponents
    (fun Z ↦ (completedRestrictionTensorDualIso
      D hD hDfin S hS hSfin r hP hQ Z i₀ h₀ hC hB T).symm)
    (fun f ↦ completedRestrictionTensorInverse_naturality
      D hD hDfin S hS hSfin r hP hQ _ i₀ h₀ hC hB T f)).symm

end ClassicalFPP.PairHecke
