import ClassicalFPP.RationalPointSmoothness
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFinitePart
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

noncomputable section

open WithConv Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff

namespace ClassicalFPP.RationalComodule

private local instance realModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance realScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- Every rational representation is smooth locally finite when regular functions are smooth. -/
theorem isSmoothLocallyFinite_of_coordinates
    {B E H K V : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [AddCommGroup V] [Module ℂ V]
    (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hc : ∀ a : B, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun k ↦ (ε k).ofConv a))
    (c : TauCeti.Comodule ℂ B V) :
    IsSmoothLocallyFinite (I := I) ((pointRepresentation c).comp ε) := by
  let := c
  intro v
  obtain ⟨S, hS, hv⟩ :=
    TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := B) (M := V) v
  let := hS
  let : Module.Finite ℂ S := hS
  let cS : TauCeti.Comodule ℂ B S := inferInstance
  let j : IntertwiningMap ((pointRepresentation cS).comp ε) ((pointRepresentation c).comp ε) :=
    ⟨(TauCeti.Subcomodule.subtype S).toLinearMap, fun k ↦ LinearMap.ext fun w ↦
      (atPoint_natural (ε k).ofConv (TauCeti.Subcomodule.subtype S).toLinearMap
        (TauCeti.Subcomodule.subtype S).map_coact w).symm⟩
  exact ⟨j.range, ⟨⟨v, hv⟩, rfl⟩,
    isSmoothFiniteRepresentation_intertwiningMap_range (inferInstance : Module.Finite ℂ S)
      (isSmoothFiniteRepresentation_of_coordinates I ε hc cS) j⟩

end ClassicalFPP.RationalComodule
