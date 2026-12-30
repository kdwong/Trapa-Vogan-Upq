import SharedGK.HeckeAlgebras.HeckeRecovery
import ClassicalFPP.AlgebraicCohomology

noncomputable section

open WithConv TauCeti.Comodule
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {C ι g : Type*} {V : Type v} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (P : GKCoordinates C g) [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "ℋ" => algebra D hD hfin P hP
local notation "ℋw" => (weakAlgebra D hD hfin P hP : Type _)
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "θ" => ofTensor D hD hfin P hP
local notation "q" => quotient D hD hfin P hP
local notation "j" => tensorQuotient D hD hfin P hP
local notation "adjU" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "c" => coefficientMap D hD hfin

variable (a : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ V)
  (ha : ∀ (v : V), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
    a (tensorQuotient D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) v = v)

local notation "E" => envelopingRepresentation D hD hfin P hP a ha
set_option quotPrecheck false in
local notation "r" => (compactCoaction D hD hfin P hP a ha).coact
local notation "e" => CompactHecke.localUnit D hD

local notation "L" => recoveredLieAction D hD hfin P hP a ha

/-- A locally unital pair Hecke module defines a module for the algebraic pair. -/
def recoverGKModule : Representations P :=
  Representations.ofCoefficients (ModuleCat.of ℂ V) (L)
    (compactCoaction D hD hfin P hP a ha) <| (GKCoordinates.compatible_iff _ _ _).mpr
    (recovered_equations D hD hfin P hP a ha)

@[simp] theorem recoverGKModule_coaction :
    (recoverGKModule D hD hfin P hP a ha).coaction = compactCoaction D hD hfin P hP a ha :=
  (inferInstance : P.Presentation).action_injective
    (Representations.action_coaction (recoverGKModule D hD hfin P hP a ha))

variable {W : Type v} [AddCommGroup W] [Module ℂ W]
  (b : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ W)
  (hb : ∀ (w : W), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
    b (tensorQuotient D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) w = w)

/-- Hecke intertwiners intertwine the recovered pair actions. -/
theorem recoverGKModule_intertwines (F : V →ₗ[ℂ] W)
    (hF : ∀ (k : ℋ) (v : V), F (a k v) = b k (F v)) :
    (recoverGKModule D hD hfin P hP a ha).Intertwines
      (recoverGKModule D hD hfin P hP b hb) F := by
  constructor
  · intro x v
    exact LinearMap.congr_fun (envelopingRepresentation_natural D hD hfin P hP a ha b hb F hF
      (UniversalEnvelopingAlgebra.ι ℂ x)) v
  · let K := compactInclusion D hD hfin P hP
    unfold Representations.coact
    rw [recoverGKModule_coaction, recoverGKModule_coaction]
    exact CompactHecke.rationalCoaction_natural D hD hfin (a.comp K) ha (b.comp K) hb F
      (fun f v ↦ hF (K f) v)


end ClassicalFPP.PairHecke
