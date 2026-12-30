import ClassicalFPP.CanonicalProductHarishChandra
import ClassicalFPP.ProductRationalCompactIsomorphisms

/-! Rational tensor decomposition for an irreducible admissible module
of the canonical product of arbitrary algebraic pairs. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u

variable {A₁ A₂ G H g h : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

/-- The actual rational tensor equivalence is obtained from the separating
compact product points; rational equivariance is a conclusion. -/
theorem reductiveProduct_rational_tensor_decomposition
    (Q₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g) [Q₁.Presentation] (Q₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) h) [Q₂.Presentation]
    (X : Representations.{u} (productPairCoordinates Q₁ Q₂))
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (hc₁ : ∀ a, Continuous fun k ↦ (ε₁ k).ofConv a)
    (hc₂ : ∀ a, Continuous fun l ↦ (ε₂ l).ofConv a) :
    ∃ (Y₁ : Representations.{u} Q₁) (Y₂ : Representations.{u} Q₂),
      Y₁.IsHarishChandra ∧ Y₁.IsIrreducible ∧ Y₂.IsHarishChandra ∧ Y₂.IsIrreducible ∧
      letI := productRationalTensor Y₁.coaction Y₂.coaction
      letI := X.coaction
      ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y₁.V ⊗[ℂ] Y₂.V) X.V,
        Function.Bijective F ∧
        (∀ z t v w, F (Y₁.action z v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y₂.action t w) =
          X.action (z, t) (F (v ⊗ₜ[ℂ] w))) := by
  obtain ⟨Y₁, Y₂, hHC₁, hI₁, hHC₂, hI₂, E, hK, hL⟩ :=
    canonicalProduct_harishChandra_tensor_decomposition Q₁ Q₂ X hX hadm
      ε₁ ε₂ hε₁ hε₂ hc₁ hc₂
  let d := productRationalTensor Y₁.coaction Y₂.coaction
  have hcol : E.toLinearMap.rTensor (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) ∘ₗ d.coact =
      X.coaction.coact ∘ₗ E.toLinearMap := by
      apply colinear_of_separatingPoints (c := d) (d := X.coaction)
        (fun kl : G × H ↦ (productPointHom A₁ A₂ ε₁ ε₂ kl).ofConv)
        (productPointHom_separating A₁ A₂ ε₁ ε₂ hε₁ hε₂) E.toLinearMap
      rintro ⟨k, l⟩
      have hh : E.toLinearMap ∘ₗ atPoint (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv d =
          (atPoint (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv X.coaction) ∘ₗ E.toLinearMap := by
        apply TensorProduct.ext'
        intro v w
        change E (atPoint (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv
          (productRationalTensor Y₁.coaction Y₂.coaction) (v ⊗ₜ[ℂ] w)) = _
        rw [productRationalTensor_atPoint, productPointHom_comp_inl, productPointHom_comp_inr]
        exact hK k l v w
      exact fun v ↦ LinearMap.congr_fun hh v
  letI := d
  letI := X.coaction
  let F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y₁.V ⊗[ℂ] Y₂.V) X.V :=
    ⟨E.toLinearMap, hcol⟩
  exact ⟨Y₁, Y₂, hHC₁, hI₁, hHC₂, hI₂, F, E.bijective, hL⟩

end ClassicalFPP.SectionFour
