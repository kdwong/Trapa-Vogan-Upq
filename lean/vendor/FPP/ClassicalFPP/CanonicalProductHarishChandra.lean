import AlgebraicFPP.ProductPresentation
import ClassicalFPP.CanonicalProductPair
import ClassicalFPP.ProductCompactPoints
import ClassicalFPP.ProductHarishChandraDecomposition

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₁ A₂ G H g h : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

/-- The irreducible Harish–Chandra decomposition for the canonical binary
product pair in Corollary 10.2. -/
theorem canonicalProduct_harishChandra_tensor_decomposition
    (Q₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g) [Q₁.Presentation] (Q₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) h) [Q₂.Presentation]
    (X : Representations.{u} (productPairCoordinates Q₁ Q₂))
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (hc₁ : ∀ a, Continuous fun k => (ε₁ k).ofConv a)
    (hc₂ : ∀ a, Continuous fun l => (ε₂ l).ofConv a) :
    ∃ (Y₁ : Representations.{u} Q₁) (Y₂ : Representations.{u} Q₂),
      Y₁.IsHarishChandra ∧ Y₁.IsIrreducible ∧ Y₂.IsHarishChandra ∧ Y₂.IsIrreducible ∧
      ∃ E : Y₁.V ⊗[ℂ] Y₂.V ≃ₗ[ℂ] X.V,
        (∀ k l v w, E (atPoint (ε₁ k).ofConv Y₁.coaction v ⊗ₜ[ℂ]
          atPoint (ε₂ l).ofConv Y₂.coaction w) =
          atPoint (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv X.coaction
            (E (v ⊗ₜ[ℂ] w))) ∧
        (∀ Z Y v w, E (Y₁.action Z v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y₂.action Y w) =
          X.action (Z, Y) (E (v ⊗ₜ[ℂ] w))) := by
  exact product_harishChandra_tensor_decomposition (A₀ := A₁ ⊗[ℝ] A₂)
    Q₁ Q₂ (productPairCoordinates_leftRestriction Q₁ Q₂)
    (productPairCoordinates_rightRestriction Q₁ Q₂) X hX hadm
    (productPointHom A₁ A₂ ε₁ ε₂) ε₁ ε₂
    (productPointHom_separating A₁ A₂ ε₁ ε₂ hε₁ hε₂) hε₁ hε₂
    (continuous_productPointHom A₁ A₂ ε₁ ε₂ hc₁ hc₂) hc₁
    (productPointHom_comp_fst A₁ A₂ ε₁ ε₂) (productPointHom_comp_snd A₁ A₂ ε₁ ε₂)

end ClassicalFPP
