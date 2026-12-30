import SharedGK.Modules.Basic
import ClassicalFPP.PairKernels
import ClassicalFPP.PairSubquotients
import ClassicalFPP.CompactMultiplicity
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.Representations

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ g

abbrev envelopingModule (X : Representations P) : Module U X.V :=
  Module.compHom X.V (UniversalEnvelopingAlgebra.lift ℂ X.action).toRingHom

/-- A morphism of joint modules commutes with the enveloping-algebra action. -/
def envelopingLinearMap {X Y : Representations P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    letI := X.envelopingModule
    letI := Y.envelopingModule
    X.V →ₗ[U] Y.V :=
  Langlands.HarishChandra.Hom.enveloping
    (Langlands.HarishChandra.mkHom f ((colinear_iff X Y f).mp hf.2.symm) hf.1)

namespace StableSubmodule

variable {X : Representations P} (S : X.StableSubmodule)

theorem exact_inclusion_projection : Function.Exact S.inclusion S.projection := by
  let _ := X.coaction
  intro v
  change S.carrier.carrier.mkQ v = 0 ↔ ∃ w : ↥S.carrier, (w : X.V) = v
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, by
    rintro ⟨w, rfl⟩
    exact w.property⟩

end StableSubmodule

theorem exact_kernel {X Y : Representations P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    Function.Exact (stableKernel hf).inclusion f := by
  let _ := X.coaction
  let _ := Y.coaction
  intro v
  change f v = 0 ↔ ∃ w : ↥(stableKernel hf).carrier, (w : X.V) = v
  exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, by
    rintro ⟨w, rfl⟩
    exact w.property⟩

theorem exact_cokernel {X Y : Representations P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    Function.Exact f (stableImage hf).projection := by
  let _ := X.coaction
  let _ := Y.coaction
  intro v
  change (stableImage hf).carrier.carrier.mkQ v = 0 ↔ ∃ w, f w = v
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact TauCeti.Comodule.Hom.mem_range

end ClassicalFPP.Representations
