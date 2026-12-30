import SharedGK.HeckeAlgebras.HeckeAction
import ClassicalFPP.AlgebraicCohomology

/-! Formulae for the convolution operators in arbitrary coefficient presentations. -/

noncomputable section

open WithConv ClassicalFPP.HeckeOperators
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι g : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (X : Representations P)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "ρU" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "c" => coefficientMap D hD hfin
local notation "𝓣" => ofTensor D hD hfin P hP
local notation "q" => quotient D hD hfin P hP

local notation "ℋw" => (weakAlgebra D hD hfin P hP : Type _)
set_option quotPrecheck false
local notation "env" => UniversalEnvelopingAlgebra.lift ℂ X.action
local notation "ax" => (P.compatible_iff _ _).mp X.compatible

def weakAction : ℋw →ₙₐ[ℂ] Module.End ℂ X.V :=
  Raw.weakAction D hD hfin hP X.action X.coaction ax

theorem weakAction_tmul (u : U) (f : ℛ) :
    letI := X.coaction
    weakAction D hD hfin hP X (𝓣 (u ⊗ₜ[ℂ] f)) =
      env u * CompactHecke.comoduleAction X.V (f : C⋆) :=
  Raw.weakAction_tmul D hD hfin hP X.action X.coaction ax u f

def action : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ X.V :=
  Raw.action D hD hfin hP X.action X.coaction ax

theorem exists_localUnit_pairAction (v : X.V) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      action D hD hfin hP X (q (𝓣 (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t))) v = v :=
  Raw.exists_localUnit_pairAction D hD hfin hP X.action X.coaction ax v

theorem action_tmul (u : U) (f : ℛ) :
    letI := X.coaction
    action D hD hfin hP X (q (𝓣 (u ⊗ₜ[ℂ] f))) =
      env u * CompactHecke.comoduleAction X.V (f : C⋆) :=
  Raw.action_tmul D hD hfin hP X.action X.coaction ax u f

theorem action_rightTensorQuotient (u : U) (f : ℛ) :
    letI := X.coaction
    action D hD hfin hP X (rightTensorQuotient D hD hfin P hP (u ⊗ₜ[ℂ] f)) =
      CompactHecke.comoduleAction X.V (f : C⋆) * env u :=
  Raw.action_rightTensorQuotient D hD hfin hP X.action X.coaction ax u f

theorem action_intertwines {Y : Representations P} (F : X.V →ₗ[ℂ] Y.V) (hF : X.Intertwines Y F)
    (k : algebra D hD hfin P hP) (v : X.V) :
    F (action D hD hfin hP X k v) = action D hD hfin hP Y k (F v) :=
  Raw.action_intertwines D hD hfin hP X.action X.coaction ax (τ := Y.action) (cW := Y.coaction)
    (hτ := (P.compatible_iff _ _).mp Y.compatible) F hF k v

end ClassicalFPP.PairHecke
