import ClassicalFPP.FiniteJointIsotypic
import ClassicalFPP.RationalFinitePointMultiplicity
import ClassicalFPP.CompactHopfIntegral
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open Representation WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₀ M G H : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup M] [Module ℂ M] [Group G] [Group H]
  {U W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

local notation "C" => ℂ ⊗[ℝ] A₀

/-- Rational compact admissibility makes every joint factor-isotypic intersection
finite-dimensional. The ambient Harish-Chandra module may be infinite-dimensional. -/
theorem finite_jointIsotypic_of_rational_admissible
    (c : RationalRepresentation A₀ M) (hadm : HasFiniteMultiplicities c)
    (ε : G × H →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (l : WithConv (C →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h1 : l 1 = 1)
    (τ : Representation ℂ G U) (σ : Representation ℂ H W) :
    FiniteDimensional ℂ ↥(isotypic τ (((pointRepresentation c).comp ε).comp (MonoidHom.inl G H)) ⊓
      isotypic σ (((pointRepresentation c).comp ε).comp (MonoidHom.inr G H))) := by
  have hC : AlgebraicPointsSeparate C :=
    fun a b hab => hε a b (fun k => hab (ε k).ofConv)
  have hf (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (d : TauCeti.Comodule ℂ C T) : letI := d; letI := c;
        Module.Finite ℂ (Hom ℂ C T M) :=
    finite_hom_finite_source c hadm T d
  let : Module.Finite ℂ
      (IntertwiningMap (jointActionQuotient τ σ) ((pointRepresentation c).comp ε)) :=
    finite_pointHom_of_rational_finiteMultiplicity c ε hε hf _ (jointActionQuotient τ σ)
  exact finite_jointIsotypic_of_quotientMultiplicity τ σ ((pointRepresentation c).comp ε)

variable [TopologicalSpace (G × H)] [IsTopologicalGroup (G × H)]
  [T2Space (G × H)] [CompactSpace (G × H)] [MeasurableSpace (G × H)] [BorelSpace (G × H)]

/-- The compact-group form of the joint-isotypic finiteness theorem, with
the normalized integral supplied by the existing Haar integral construction. -/
theorem finite_jointIsotypic_of_compact_admissible
    (c : RationalRepresentation A₀ M) (hadm : HasFiniteMultiplicities c)
    (ε : G × H →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (hc : ∀ a : C, Continuous fun k => (ε k).ofConv a)
    (τ : Representation ℂ G U) (σ : Representation ℂ H W) :
    FiniteDimensional ℂ ↥(isotypic τ (((pointRepresentation c).comp ε).comp (MonoidHom.inl G H)) ⊓
      isotypic σ (((pointRepresentation c).comp ε).comp (MonoidHom.inr G H))) :=
  finite_jointIsotypic_of_rational_admissible c hadm ε hε (CompactHecke.compactIntegral ε hc)
    (CompactHecke.compactIntegral_isLeftIntegral ε hc hε) (CompactHecke.compactIntegral_one ε hc) τ σ

end ClassicalFPP
