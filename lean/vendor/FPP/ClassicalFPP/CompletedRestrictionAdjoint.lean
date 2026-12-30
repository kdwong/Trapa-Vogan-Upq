import ClassicalFPP.CompletedRestrictionTensor
import ClassicalFPP.RegularCompletionAdjointComparison
import ClassicalFPP.BernsteinAdjointAction

noncomputable section
open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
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
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C d) x = ⁅P.inclusion d, x⁆)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)

local notation "T" => adjointModule P hP hder
local notation "T₀" => restrictCompact r (T)
local instance completedAdjointFinite : FiniteDimensional ℂ (T).V :=
  inferInstanceAs (FiniteDimensional ℂ g)
local instance completedRestrictedAdjointFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ g)

local notation "Res" => completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ
local notation "G" => tensorRight (finiteDualModule hC (T)) hC
local notation "G₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "F₀" => tensorRight (T₀) hB
local notation "μᵛ" => adjointActionCurried P hP hder hC
local notation "ν" => restrictedAdjointAction r hP hder hB
local notation "νᵛ" => transposeTensorEvaluation hB (T₀) (ν)
local notation "e" => completedRestrictionTensorDualNatIso
  D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (T)

attribute [local irreducible] regularCompletionEnvelopingAction

variable (X : Representations.{u} P)
local notation "RX" => CategoryTheory.Functor.obj (Res) X
local notation "Y" => CategoryTheory.Functor.obj (G) X
local notation "RY" => CategoryTheory.Functor.obj (Res) (Y)
local notation "CX" => RegularCompletion D hD hDfin hP X
local notation "ιX" => completedRestrictionInclusion D hD hDfin S hS hSfin r hP hQ X
local notation "ιY" => completedRestrictionInclusion D hD hDfin S hS hSfin r hP hQ (Y)
local notation "Θ" => regularCompletionTensorDualEquiv D hD hDfin i₀ h₀ hP hC (T) X
local notation "uX" => CategoryTheory.Functor.map (Res) (CategoryTheory.NatTrans.app (μᵛ) X)
local notation "J" => completedRestrictionTensorForwardEvaluation
  D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB (T)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Completed restriction carries the transposed coefficient action to the
evaluation of the recovered ambient Lie action. -/
theorem completedRestriction_adjointEvaluation :
    (F₀).map (uX) ≫ (J) = (ν).app (RX) := by
  apply Representations.hom_ext
  refine TensorProduct.ext' (fun (v : (RX).V) (x : g) ↦ ?_)
  apply completedRestrictionInclusion_injective D hD hDfin S hS hSfin r hP hQ X
  let E : CX ⊗[ℂ] Module.Dual ℂ g ≃ₗ[ℂ] (g →ₗ[ℂ] CX) :=
    (TensorProduct.comm ℂ CX (Module.Dual ℂ g)).trans (dualTensorHomEquiv ℂ g CX)
  let F := (ιX) v
  let w := Representations.linearMap (uX) v
  let post := regularCompletionAdjointCurriedMap D hD hDfin hP X hC hder
  have hw : (ιY) w = post F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro h
    exact (completedRestrictionFunctor_map_apply
      D hD hDfin S hS hSfin r hP hQ ((μᵛ).app X) v h).trans
        (regularCompletionAdjointCurriedMap_apply D hD hDfin hP X hC hder F h).symm
  have hc : (Θ) (post F) = regularCompletionAdjointTransposeFull D hD hDfin hP X F :=
    (congrArg (Θ)
      (regularCompletionAdjointComparison D hD hDfin hP X i₀ h₀ hC hder F).symm).trans
        ((Θ).apply_symm_apply _)
  have hl : (ιX) (Representations.linearMap (J) (w ⊗ₜ[ℂ] x)) =
      E ((Θ) ((ιY) w)) x :=
    completedRestrictionTensorForwardEvaluationFull_tmul
      D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB (T) w x
  have he : E (regularCompletionAdjointTransposeFull D hD hDfin hP X F) x =
      regularCompletionEnvelopingAction D hD hDfin hP X (UniversalEnvelopingAlgebra.ι ℂ x) F :=
    regularCompletionAdjointTransposeFull_eval D hD hDfin hP X F x
  have hr := completedRestrictionInclusion_lie D hD hDfin S hS hSfin r hP hQ X x v
  change (ιX) (Representations.linearMap (J) (w ⊗ₜ[ℂ] x)) =
    (ιX) ((RX).action x v)
  exact hl.trans ((congrArg (fun H ↦ E ((Θ) H) x) hw).trans
    ((congrArg (fun z ↦ E z x) hc).trans (he.trans hr.symm)))

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The natural tensor comparison identifies the transposes of the two
ambient Lie algebra evaluations. -/
theorem completedRestriction_adjointAction :
    (Res).map ((μᵛ).app X) ≫ (e).hom.app X = (νᵛ).app (RX) := by
  change (uX) ≫ completedRestrictionTensorForward
    D hD hDfin S hS hSfin r hP hQ X i₀ h₀ hC hB (T) = _
  have he := congrArg (tensorDualHomLinearEquiv hB (T₀) (RX) (RX))
    (completedRestriction_adjointEvaluation D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hder hC hB X)
  have ht := tensorDualHomLinearEquiv_precomp hB (T₀) (uX) (J)
  have hn : tensorDualHomLinearEquiv hB (T₀) (RX) (RX) ((ν).app (RX)) =
      (νᵛ).app (RX) := by
    change _ = (tensorDualAdjunction hB (T₀)).homEquiv (RX) (RX) ((ν).app (RX))
    rw [tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  exact ht.symm.trans (he.trans hn)


local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "F" => tensorRight (T) hC
local notation "μ" => adjointActionNatTrans P hP hder hC

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Bernstein projection for tensoring with the ambient adjoint representation. -/
def bernsteinAdjointProjectionIso : (Ind) ⋙ (F) ≅ (F₀) ⋙ (Ind) :=
  bernsteinAdjointTensorIso D hD hDfin S hS hSfin r hP hQ hder hC hB (e)

variable [EnoughProjectives (Representations.{u} Q)]
local instance completedAdjoint_preservesProjectives : (F₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (T₀)
local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Bernstein projection carries the derived inducing action to the
ambient Lie algebra action, without an additional completion hypothesis. -/
theorem bernsteinDerived_adjointAction
    {Z : Representations.{u} Q} (JZ : ProjectiveResolution Z) (n : ℕ) :
    (LeftDerived.projectionIsoObj (Ind) (F) (F₀)
      (bernsteinAdjointProjectionIso D hD hDfin S hS hSfin r hP hQ
        i₀ h₀ hder hC hB) n JZ).hom ≫
      (LInd n).map ((ν).app Z) = (μ).app ((LInd n).obj Z) :=
  bernsteinDerived_adjointAction_of_completion D hD hDfin S hS hSfin r hP hQ hder hC hB
    (e) (fun X' ↦ completedRestriction_adjointAction D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hder hC hB X') JZ n

end ClassicalFPP.PairHecke
