import ClassicalFPP.RegularCompletionCompact
import ClassicalFPP.RegularCompletionAction
import ClassicalFPP.CompletedRestriction

noncomputable section
open WithConv TauCeti.Comodule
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

attribute [local irreducible] action regularCompletionCompactAction completedHomAction
  regularCompletionEnvelopingAction

local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "π₀" => tensorQuotient S hS hSfin Q hQ
local notation "RR" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ
local notation "A" => completedHomAction D hD hDfin S hS hSfin r hP hQ X
local notation "RX" => completedRestriction D hD hDfin S hS hSfin r hP hQ X
local notation "pull" => CompactHecke.pullback r.coordinate.toCoalgHom
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "B⋆" => WithConv (B →ₗ[ℂ] ℂ)



/-- Evaluation of the right-multiplier action on full completion. -/
theorem completedHomAction_apply (k : ℋ₀)
    (F : RegularCompletion D hD hDfin hP X) (h : ℋ) :
    ((A) k F).val h = F.val (RR k h) := by
  unfold completedHomAction
  exact BalancedTensor.homAction_apply
    (restrictionRightLinear D hD hDfin S hS hSfin r hP hQ)
    (NonUnitalAlgHom.lmul ℂ ℋ) (action D hD hDfin hP X)
    (fun a b y ↦ (restrictionRightLinear_left D hD hDfin S hS hSfin r hP hQ b a y).symm)
    (restrictionRightLinear_mul D hD hDfin S hS hSfin r hP hQ) k F h

/-- The compact generator acts on full completion by pulled-back convolution. -/
theorem completedHomAction_compact (k : CompactHecke.algebra S)
    (F : RegularCompletion D hD hDfin hP X) :
    (A) (π₀ (1 ⊗ₜ[ℂ] k)) F =
      regularCompletionCompactAction (P := P) D hD hDfin hP X (pull (k : B⋆)) F := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  exact (completedHomAction_apply D hD hDfin S hS hSfin r hP hQ X _ F h).trans
    ((congrArg F.val
      ((restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ 1 k h).trans
        (congrArg (rightCompactQuotient D hD hDfin P hP (pull (k : B⋆)))
          (rightEnvelopingQuotient_one D hD hDfin P hP h)))).trans
      (regularCompletionCompactAction_apply (P := P) D hD hDfin hP X
        (pull (k : B⋆)) F h).symm)

/-- Inclusion of the locally unital completed restriction into full regular completion. -/
abbrev completedRestrictionInclusion :
    (RX).V →ₗ[ℂ] RegularCompletion D hD hDfin hP X :=
  (BalancedTensor.localVectors (A) (fun t ↦
    π₀ (1 ⊗ₜ[ℂ] CompactHecke.localUnit S hS t))).subtype

local notation "ιR" => completedRestrictionInclusion D hD hDfin S hS hSfin r hP hQ X


theorem completedRestrictionInclusion_injective :
    Function.Injective (ιR) := Subtype.val_injective

/-- Inclusion intertwines the smaller Hecke action with its right-multiplier action. -/
theorem completedRestrictionInclusion_hecke (k : ℋ₀) (v : (RX).V) :
    ιR (action S hS hSfin hQ (RX) k v) = (A) k (ιR v) := by
  exact congrArg
    (fun a : ℋ₀ →ₙₐ[ℂ] Module.End ℂ (RX).V ↦ ιR (a k v))
    (completedRestriction_pairAction D hD hDfin S hS hSfin r hP hQ X)

set_option maxHeartbeats 250000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inclusion intertwines all smaller compact convolution functionals. -/
theorem completedRestrictionInclusion_convolution :
    letI := (RX).coaction
    ∀ (f : B⋆) (v : (RX).V),
      ιR (CompactHecke.comoduleAction (RX).V f v) =
        regularCompletionCompactAction (P := P) D hD hDfin hP X (pull f) (ιR v) := by
  let _ := (RX).coaction
  let b := (regularCompletionCompactAction (P := P) D hD hDfin hP X).comp
    (pull).toNonUnitalAlgHom
  have hk : ∀ (k : CompactHecke.algebra S) (v : (RX).V),
      ιR (CompactHecke.comoduleAction (RX).V (k : B⋆) v) = b (k : B⋆) (ιR v) := by
    intro k v
    have he := pairAction_compact_apply S hS hSfin hQ (RX) k v
    change ιR (LinearMap.tensorComponent (k : B⋆).ofConv ((RX).coact v)) =
      regularCompletionCompactAction (P := P) D hD hDfin hP X (pull (k : B⋆)) (ιR v)
    exact (congrArg (ιR) he.symm).trans
      ((completedRestrictionInclusion_hecke D hD hDfin S hS hSfin r hP hQ X _ v).trans
        (completedHomAction_compact D hD hDfin S hS hSfin r hP hQ X k (ιR v)))
  have hf := CompactHecke.full_action_of_compact S hS b (ιR) hk
  intro f v
  have hb : b f =
      regularCompletionCompactAction (P := P) D hD hDfin hP X (pull f) := by
    unfold b NonUnitalAlgHom.comp AlgHom.toNonUnitalAlgHom
    rfl
  exact (hf f v).trans (congrArg
    (fun a : Module.End ℂ (RegularCompletion D hD hDfin hP X) ↦ a (ιR v)) hb)


set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The recovered Lie action is the restriction of the full enveloping action. -/
theorem completedRestrictionInclusion_lie (x : g) (v : (RX).V) :
    ιR ((RX).action x v) =
      regularCompletionEnvelopingAction (P := P) D hD hDfin hP X
        (UniversalEnvelopingAlgebra.ι ℂ x) (ιR v) := by
  let _ := (RX).coaction
  have eunit := exists_localUnit_pairAction S hS hSfin hQ (RX) v
  let s := eunit.choose
  have hs := eunit.choose_spec
  let e := CompactHecke.localUnit S hS s
  have hv : action S hS hSfin hQ (RX) (π₀ (1 ⊗ₜ[ℂ] e)) v = v :=
    hs s Finset.Subset.rfl
  have hc : CompactHecke.comoduleAction (RX).V (e : B⋆) v = v :=
    (pairAction_compact_apply S hS hSfin hQ (RX) e v).symm.trans hv
  have hf : regularCompletionCompactAction (P := P) D hD hDfin hP X
      (pull (e : B⋆)) (ιR v) = ιR v :=
    (completedRestrictionInclusion_convolution D hD hDfin S hS hSfin r hP hQ X (e : B⋆) v).symm.trans
      (congrArg (ιR) hc)
  let u := UniversalEnvelopingAlgebra.ι ℂ x
  have hl : action S hS hSfin hQ (RX) (π₀ (u ⊗ₜ[ℂ] e)) v = (RX).action x v := by
    have ht := pairAction_tmul_apply S hS hSfin hQ (RX) u e v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply] at ht
    exact ht.trans (congrArg ((RX).action x) hc)
  have hm := (congrArg (ιR) hl.symm).trans
    (completedRestrictionInclusion_hecke D hD hDfin S hS hSfin r hP hQ X
      (π₀ (u ⊗ₜ[ℂ] e)) v)
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  have he : (ιR ((RX).action x v)).val h =
      (ιR v).val (RR (π₀ (u ⊗ₜ[ℂ] e)) h) :=
    (congrArg (fun F : RegularCompletion D hD hDfin hP X ↦ F.val h) hm).trans
      (completedHomAction_apply D hD hDfin S hS hSfin r hP hQ X
        (π₀ (u ⊗ₜ[ℂ] e)) (ιR v) h)
  have hh : (ιR v).val
      (rightCompactQuotient D hD hDfin P hP (pull (e : B⋆))
        (rightEnvelopingQuotient D hD hDfin P hP u h)) =
      (ιR v).val (rightEnvelopingQuotient D hD hDfin P hP u h) :=
    (regularCompletionCompactAction_apply (P := P) D hD hDfin hP X
      (pull (e : B⋆)) (ιR v) (rightEnvelopingQuotient D hD hDfin P hP u h)).symm.trans
      (congrArg (fun F : RegularCompletion D hD hDfin hP X ↦
        F.val (rightEnvelopingQuotient D hD hDfin P hP u h)) hf)
  exact he.trans (((congrArg (ιR v).val
    (restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ u e h)).trans hh).trans
      (regularCompletionEnvelopingAction_apply D hD hDfin hP X u (ιR v) h).symm)

end ClassicalFPP.PairHecke
