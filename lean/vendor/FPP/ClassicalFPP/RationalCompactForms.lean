import ClassicalFPP.CompactOrthogonality
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.RationalSemisimple
import ClassicalFPP.CompactHopfIntegral
import ClassicalFPP.IsotypicRestriction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open WithConv
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {K B V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
  (hc : ∀ a : B, Continuous fun k ↦ (ε k).ofConv a)

include hc in
/-- Every finite-dimensional rational representation has a positive form invariant under compact points. -/
theorem exists_positive_invariant_form_of_compactPoints [FiniteDimensional ℂ V]
    (c : TauCeti.Comodule ℂ B V) :
    ∃ p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, p.IsSymm ∧
      (∀ k v w, p (((pointRepresentation c).comp ε) k v)
        (((pointRepresentation c).comp ε) k w) = p v w) ∧
      ∀ v, v ≠ 0 → 0 < (p v v).re := by
  let e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
    (Module.finBasis ℂ V).equivFun.trans
      (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ V) → ℂ)).symm
  let : NormedAddCommGroup V := NormedAddCommGroup.induced V _ e e.injective
  let : InnerProductSpace ℂ V := InnerProductSpace.induced e
  let ρ := (pointRepresentation c).comp ε
  have hρ := continuous_restriction_orbit ε hc c
  exact ⟨averagedHermitianForm ρ hρ, averagedHermitianForm_symm ρ hρ,
    averagedHermitianForm_invariant ρ hρ, averagedHermitianForm_positive ρ hρ⟩

include hc in
/-- A rationally vanishing intertwining space forces every compact-invariant pairing to vanish. -/
theorem invariant_pairing_zero_of_compactPoints
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W]
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B W)
    (hzero : letI := c
      letI := d
      ∀ f : TauCeti.Comodule.Hom ℂ B U W, f = 0)
    (b : U →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hb : ∀ k u w, b (((pointRepresentation c).comp ε) k u)
      (((pointRepresentation d).comp ε) k w) = b u w) (u : U) (w : W) : b u w = 0 := by
  let := c
  let := d
  let E := restrictionHomEquiv ε hε c d
  let : Subsingleton (Representation.IntertwiningMap
      ((pointRepresentation c).comp ε) ((pointRepresentation d).comp ε)) :=
    ⟨fun f g ↦ E.symm.injective ((hzero _).trans (hzero _).symm)⟩
  obtain ⟨p, hs, hinv, hp⟩ := exists_positive_invariant_form_of_compactPoints ε hc d
  exact invariant_pairing_zero_of_positive_reference ((pointRepresentation c).comp ε)
    ((pointRepresentation d).comp ε) p hs hp hinv b hb u w

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.CompactType

open ClassicalFPP.RationalComodule

variable {K A₀ V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommRing A₀] [HopfAlgebra ℝ A₀] [AddCommGroup V] [Module ℂ V]

/-- Inequivalent rational compact types are orthogonal on their full isotypic spaces. -/
theorem isotypic_orthogonal_of_compactPoints (τ σ : CompactType A₀)
    [IsEmpty (Representation.Equiv (pointRepresentation τ.action) (pointRepresentation σ.action))]
    (ρ : RationalRepresentation A₀ V)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ k v w, b (atPoint (ε k).ofConv ρ v) (atPoint (ε k).ofConv ρ w) = b v w)
    (x y : V) (hx : x ∈ τ.isotypic ρ) (hy : y ∈ σ.isotypic ρ) : b x y = 0 := by
  let := τ.action
  let := σ.action
  let := ρ
  let := τ.simple.1
  let := σ.simple.1
  have hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀) :=
    fun a b h ↦ hε a b fun k ↦ h (ε k).ofConv
  let : Representation.IsIrreducible (pointRepresentation τ.action) :=
    pointRepresentation_irreducible hB τ.action τ.simple.2
  let : Representation.IsIrreducible (pointRepresentation σ.action) :=
    pointRepresentation_irreducible hB σ.action σ.simple.2
  let δ := (pointRepresentation τ.action).comp ε
  let η := (pointRepresentation σ.action).comp ε
  let ξ := (pointRepresentation ρ).comp ε
  let E := (restrictionHomEquiv ε hε τ.action σ.action).symm.trans
    (pointHomEquiv hB τ.action σ.action)
  let : Subsingleton (Representation.IntertwiningMap δ η) :=
    ⟨fun f g ↦ E.injective (Subsingleton.elim _ _)⟩
  obtain ⟨p, hs, hinv, hp⟩ := exists_positive_invariant_form_of_compactPoints ε hc σ.action
  have heτ : ClassicalFPP.isotypic δ ξ = τ.isotypic ρ :=
    (restriction_isotypic ε hε τ.action ρ).trans (τ.evaluation_range ρ)
  have heσ : ClassicalFPP.isotypic η ξ = σ.isotypic ρ :=
    (restriction_isotypic ε hε σ.action ρ).trans (σ.evaluation_range ρ)
  exact isotypic_orthogonal_of_positive_reference δ η p hs hp hinv ξ b hb x y
    (heτ.symm ▸ hx) (heσ.symm ▸ hy)

/-- A nondegenerate invariant Hermitian form restricts nondegenerately to every full rational type. -/
theorem isotypic_nondegenerate_of_compactPoints (τ : CompactType A₀)
    (ρ : RationalRepresentation A₀ V)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.Nondegenerate) (hs : b.IsSymm)
    (hinv : ∀ k v w, b (atPoint (ε k).ofConv ρ v) (atPoint (ε k).ofConv ρ w) = b v w) :
    (b.domRestrict₁₂ (τ.isotypic ρ) (τ.isotypic ρ)).Nondegenerate := by
  let := τ.action
  let := ρ
  let δ := (pointRepresentation τ.action).comp ε
  let ξ := (pointRepresentation ρ).comp ε
  let : Representation.IsIrreducible δ := restriction_irreducible ε hε τ.action τ.simple
  let : Representation.IsSemisimpleRepresentation ξ := restriction_semisimple ε hε
    (CompactHecke.isLinearlyReductive_of_compactPoints ε hc hε) ρ
  obtain ⟨p, hp, hpinv, hpos⟩ := exists_positive_invariant_form_of_compactPoints ε hc τ.action
  have he : ClassicalFPP.isotypic δ ξ = τ.isotypic ρ :=
    (restriction_isotypic ε hε τ.action ρ).trans (τ.evaluation_range ρ)
  rw [← he]
  exact isotypic_nondegenerate_of_positive_reference δ ξ p hp hpos hpinv b hb hs hinv

end ClassicalFPP.CompactType
