import SharedGK.HeckeAlgebras.HeckeEquations
import ClassicalFPP.PairHeckeModule
import ClassicalFPP.PairHeckeAction

noncomputable section

open WithConv
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

universe v

variable {C ι g : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "ℋ" => algebra D hD hfin P hP
local notation "j" => tensorQuotient D hD hfin P hP
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "π" => action D hD hfin hP

theorem pairAction_tmul_apply (X : Representations.{v} P) (u : 𝕌) (f : ℛ) (x : X.V) :
    π X (j (u ⊗ₜ[ℂ] f)) x =
      UniversalEnvelopingAlgebra.lift ℂ X.action u
        (LinearMap.tensorComponent (f : C⋆).ofConv (X.coact x)) :=
  LinearMap.congr_fun (action_tmul D hD hfin hP X u f) x

theorem pairAction_compact_apply (X : Representations.{v} P) (f : ℛ) (x : X.V) :
    π X (j (1 ⊗ₜ[ℂ] f)) x = LinearMap.tensorComponent (f : C⋆).ofConv (X.coact x) := by
  rw [pairAction_tmul_apply, map_one, Module.End.one_apply]

/-- Intertwining the Hecke actions is equivalent to intertwining the actions of the algebraic pair. -/
theorem action_intertwines_iff {X Y : Representations.{v} P} (F : X.V →ₗ[ℂ] Y.V) :
    (∀ (k : ℋ) (x : X.V), F (π X k x) = π Y k (F x)) ↔ X.Intertwines Y F :=
  Raw.action_intertwines_iff D hD hfin hP
    X.action X.coaction ((P.compatible_iff _ _).mp X.compatible)
    Y.action Y.coaction ((P.compatible_iff _ _).mp Y.compatible) F

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (a : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ V)
  (ha : ∀ (x : V), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
    a (tensorQuotient D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) x = x)

local notation "Xrec" => recoverGKModule D hD hfin P hP a ha
local notation "E" => envelopingRepresentation D hD hfin P hP a ha

/-- Recovering the pair actions and then forming their Hecke action gives back the original action. -/
theorem recoverGKModule_action : π Xrec = a :=
  by
    have he (c : TauCeti.Comodule ℂ C V) (hc : c = compactCoaction D hD hfin P hP a ha) :
        ∀ h, Raw.action D hD hfin hP (recoveredLieAction D hD hfin P hP a ha) c h = a := by
      subst c
      intro h
      exact Raw.recovered_action D hD hfin hP a ha
    exact he (Xrec).coaction (recoverGKModule_coaction D hD hfin P hP a ha)
      ((P.compatible_iff _ _).mp (Xrec).compatible)

end ClassicalFPP.PairHecke
