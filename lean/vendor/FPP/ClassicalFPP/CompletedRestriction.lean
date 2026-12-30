import ClassicalFPP.BernsteinCompact
import ClassicalFPP.PairHeckeLocalPart
import ClassicalFPP.BalancedTensorAdjunction

noncomputable section

open scoped DirectSum TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "R" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ
local notation "L" => NonUnitalAlgHom.lmul ℂ ℋ
local notation "hcomm" => (fun a b y ↦ Eq.symm (restrictionRightLinear_left D hD hDfin S hS hSfin r hP hQ b a y))
local notation "hright" => restrictionRightLinear_mul D hD hDfin S hS hSfin r hP hQ
local notation "e₀" => (fun t ↦ tensorQuotient S hS hSfin Q hQ (1 ⊗ₜ[ℂ] CompactHecke.localUnit S hS t))
local notation "hunit" => exists_left_localUnit S hS hSfin Q hQ

variable (Y : Representations.{u} P)

local notation "aY" => action D hD hDfin hP Y

/-- The Hecke algebra of the smaller pair acts on the equivariant maps from the larger Hecke algebra. -/
def completedHomAction : ℋ₀ →ₙₐ[ℂ] Module.End ℂ (BalancedTensor.intertwiners L aY) :=
  BalancedTensor.homAction R L aY hcomm hright

local notation "completedAct" => completedHomAction D hD hDfin S hS hSfin r hP hQ Y

/-- The vectors of completed restriction fixed by sufficiently large local identities. -/
abbrev completedRestrictionCarrier : Type _ := ↥(BalancedTensor.localVectors completedAct e₀)

/-- The action of the smaller Hecke algebra on completed restriction. -/
def completedRestrictionAction : ℋ₀ →ₙₐ[ℂ] Module.End ℂ
    (completedRestrictionCarrier D hD hDfin S hS hSfin r hP hQ Y) :=
  BalancedTensor.localAction completedAct e₀ hunit

/-- Completed restriction as a module for the smaller pair. -/
def completedRestriction : Representations.{u} Q :=
  recoverLocalPart S hS hSfin hQ completedAct

/-- Reconstruction recovers the locally unital Hecke action of completed restriction. -/
theorem completedRestriction_pairAction :
    action S hS hSfin hQ (completedRestriction D hD hDfin S hS hSfin r hP hQ Y) =
      completedRestrictionAction D hD hDfin S hS hSfin r hP hQ Y := by
  have h := recoverLocalPart_action S hS hSfin hQ completedAct
  exact h

end ClassicalFPP.PairHecke
