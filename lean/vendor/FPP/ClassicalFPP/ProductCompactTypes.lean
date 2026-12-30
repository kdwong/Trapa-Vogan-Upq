import ClassicalFPP.ProductCompactPoints
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExternalTensorGroupDecomposition

noncomputable section

open Representation WithConv ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

private theorem compactSimple_externalTensor
    {C G H : Type*} {V : Type} [CommRing C] [HopfAlgebra ℂ C] [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ε : G × H →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (c : TauCeti.Comodule ℂ C V)
    (hs : letI := c;
      Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ C V, S = ⊥ ∨ S = ⊤) :
    ∃ (δ : FDRep ℂ G) (η : FDRep ℂ H), IsIrreducible δ.ρ ∧ IsIrreducible η.ρ ∧
      Nonempty (Representation.Equiv
        (Representation.tprod (δ.ρ.comp (MonoidHom.fst G H))
          (η.ρ.comp (MonoidHom.snd G H))) ((pointRepresentation c).comp ε)) := by
  let : IsIrreducible (FDRep.of ((pointRepresentation c).comp ε)).ρ := by
    simpa only [FDRep.of_ρ'] using restriction_irreducible ε hε c hs
  simpa only [FDRep.of_ρ'] using exists_irreducible_externalTensorProduct_factors
    (FDRep.of ((pointRepresentation c).comp ε))

set_option maxHeartbeats 60000 in
/-- Every rational compact type of the product in Corollary 10.2 has an
irreducible external tensor realization on the compact points. -/
theorem productCompactType_externalTensor
    {A₁ A₂ G H : Type*} [CommRing A₁] [HopfAlgebra ℝ A₁]
    [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (τ : CompactType (A₁ ⊗[ℝ] A₂)) :
    ∃ (δ : FDRep ℂ G) (η : FDRep ℂ H), IsIrreducible δ.ρ ∧ IsIrreducible η.ρ ∧
      Nonempty (Representation.Equiv
        (Representation.tprod (δ.ρ.comp (MonoidHom.fst G H))
          (η.ρ.comp (MonoidHom.snd G H)))
        ((pointRepresentation τ.action).comp (productPointHom A₁ A₂ ε₁ ε₂))) := by
  have hsep := productPointHom_separating A₁ A₂ (G := G) (H := H) ε₁ ε₂ hε₁ hε₂
  have hfac := compactSimple_externalTensor (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (G := G) (H := H) (V := Fin τ.dim → ℂ)
    (productPointHom A₁ A₂ ε₁ ε₂) hsep τ.action τ.simple
  exact hfac

end ClassicalFPP
