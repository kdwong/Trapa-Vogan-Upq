import ClassicalFPP.PointRepresentation
import ClassicalFPP.FiniteIsotypicEvaluation
import ClassicalFPP.CompactMultiplicity
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups

namespace ClassicalFPP.RationalComodule

variable {B U V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [c : TauCeti.Comodule ℂ B U] [d : TauCeti.Comodule ℂ B V]

local notation "Hom" => TauCeti.Comodule.Hom ℂ B U V

/-- Evaluation on a finite-dimensional simple rational type is injective. -/
theorem evaluation_injective [FiniteDimensional ℂ U]
    (hB : AlgebraicPointsSeparate B)
    (hs : Nontrivial U ∧ ∀ S : TauCeti.Subcomodule ℂ B U, S = ⊥ ∨ S = ⊤) :
    Function.Injective (evaluation (A := B) (U := U) (V := V)) := by
  let := hs.1
  let δ := pointRepresentation c
  let ρ := pointRepresentation d
  let E := pointHomEquiv hB c d
  let : Representation.IsIrreducible δ := pointRepresentation_irreducible hB c hs.2
  let T := TensorProduct.congr E (LinearEquiv.refl ℂ U)
  have he : (multiplicityEvaluation δ ρ).comp T.toLinearMap = evaluation := by
    apply TensorProduct.ext'
    intro f u
    rfl
  intro x y h
  apply T.injective
  apply ClassicalFPP.multiplicityEvaluation_injective δ ρ
  exact (LinearMap.congr_fun he x).trans (h.trans (LinearMap.congr_fun he y).symm)

/-- The multiplicity tensor a simple rational type is its full isotypic space. -/
def evaluationEquiv [FiniteDimensional ℂ U]
    (hB : AlgebraicPointsSeparate B)
    (hs : Nontrivial U ∧ ∀ S : TauCeti.Subcomodule ℂ B U, S = ⊥ ∨ S = ⊤) :
    Hom ⊗[ℂ] U ≃ₗ[ℂ] LinearMap.range (evaluation (A := B) (U := U) (V := V)) :=
  LinearEquiv.ofInjective _ (evaluation_injective hB hs)

@[simp] theorem evaluationEquiv_tmul [FiniteDimensional ℂ U]
    (hB : AlgebraicPointsSeparate B)
    (hs : Nontrivial U ∧ ∀ S : TauCeti.Subcomodule ℂ B U, S = ⊥ ∨ S = ⊤)
    (f : Hom) (u : U) : (evaluationEquiv hB hs (f ⊗ₜ[ℂ] u) : V) = f u := rfl

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.CompactType

variable {A₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup V] [Module ℂ V] (τ : CompactType A₀) (ρ : RationalRepresentation A₀ V)

/-- Full isotypic evaluation for a rational compact representation of arbitrary multiplicity. -/
def multiplicityEvaluationEquiv
    (hB : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) :
    letI := τ.action
    letI := ρ
    TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V ⊗[ℂ] (Fin τ.dim → ℂ)
      ≃ₗ[ℂ] τ.isotypic ρ := by
  letI := τ.action
  letI := ρ
  exact (RationalComodule.evaluationEquiv
    (B := ℂ ⊗[ℝ] A₀) (U := Fin τ.dim → ℂ) (V := V) hB τ.simple).trans
    (LinearEquiv.ofEq _ _ (τ.evaluation_range ρ))

theorem isotypic_finite
    (hB : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hadm : HasFiniteMultiplicities ρ) : Module.Finite ℂ (τ.isotypic ρ) := by
  let := τ.action
  let := ρ
  let := hadm τ.dim τ.action τ.simple
  exact Module.Finite.equiv (τ.multiplicityEvaluationEquiv ρ hB)

theorem finrank_isotypic
    (hB : RationalComodule.AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hadm : HasFiniteMultiplicities ρ) :
    letI := τ.action
    letI := ρ
    Module.finrank ℂ (τ.isotypic ρ) =
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V) * τ.dim := by
  let := τ.action
  let := ρ
  let := hadm τ.dim τ.action τ.simple
  let : Module.Free ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V) :=
    Module.Free.of_equiv (RationalComodule.pointHomEquiv hB τ.action ρ).symm
  rw [← (τ.multiplicityEvaluationEquiv ρ hB).finrank_eq, Module.finrank_tensorProduct]
  simp only [Module.finrank_pi, Fintype.card_fin]

end ClassicalFPP.CompactType
