import ClassicalFPP.CanonicalProductPair
import ClassicalFPP.ProductCoordinateTangentEquiv
import ClassicalFPP.ProductLieComparison
import ClassicalFPP.ProductCartanInvolution

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups

namespace ClassicalFPP

private theorem product_complexification_parts
    {g h : Type*} [LieRing g] [LieAlgebra ℝ g] [LieRing h] [LieAlgebra ℝ h]
    (ℓ : ℂ →ₗ[ℝ] ℝ) (z : ℂ ⊗[ℝ] (g × h)) :
    (complexificationPart ℓ (productComplexificationLieEquiv g h z).1,
      complexificationPart ℓ (productComplexificationLieEquiv g h z).2) =
      complexificationPart ℓ z := by
  have h₁ : (LinearMap.fst ℝ g h).baseChange ℂ =
      (LinearMap.fst ℂ (ℂ ⊗[ℝ] g) (ℂ ⊗[ℝ] h)).comp
        (productComplexificationLieEquiv g h).toLinearEquiv.toLinearMap :=
    TensorProduct.AlgebraTensorModule.ext (fun _ _ => rfl)
  have h₂ : (LinearMap.snd ℝ g h).baseChange ℂ =
      (LinearMap.snd ℂ (ℂ ⊗[ℝ] g) (ℂ ⊗[ℝ] h)).comp
        (productComplexificationLieEquiv g h).toLinearEquiv.toLinearMap :=
    TensorProduct.AlgebraTensorModule.ext (fun _ _ => rfl)
  apply Prod.ext
  · have hp := complexificationPart_baseChange ℓ (LinearMap.fst ℝ g h) z
    rw [h₁] at hp
    exact hp
  · have hp := complexificationPart_baseChange ℓ (LinearMap.snd ℝ g h) z
    rw [h₂] at hp
    exact hp

private theorem product_complexified_fixed_iff
    {g h : Type*} [LieRing g] [LieAlgebra ℝ g] [LieRing h] [LieAlgebra ℝ h]
    (θ : g ≃ₗ⁅ℝ⁆ g) (φ : h ≃ₗ⁅ℝ⁆ h) (z : ℂ ⊗[ℝ] (g × h)) :
    z ∈ complexifiedLieSubalgebra (fixedLieSubalgebra (productCartanTheta θ φ)) ↔
      (productComplexificationLieEquiv g h z).1 ∈ complexifiedLieSubalgebra (fixedLieSubalgebra θ) ∧
      (productComplexificationLieEquiv g h z).2 ∈ complexifiedLieSubalgebra (fixedLieSubalgebra φ) := by
  simp only [mem_complexifiedLieSubalgebra_iff, mem_fixedLieSubalgebra]
  rw [← product_complexification_parts Complex.reLm z,
    ← product_complexification_parts Complex.imLm z]
  change ((θ.toLinearEquiv.prodCongr φ.toLinearEquiv) _ = _ ∧
    (θ.toLinearEquiv.prodCongr φ.toLinearEquiv) _ = _) ↔ _
  simp only [LinearEquiv.prodCongr_apply, Prod.mk.injEq]
  exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨⟨a, c⟩, ⟨b, d⟩⟩,
    fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ => ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)

/-- The compact Lie inclusion into the complexification of the original
real product Lie algebra in Corollary 10.2. -/
def productCartanInclusion :
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] (g × h)) :=
  (productComplexificationLieEquiv g h).symm.toLieHom.comp
    (productPairCoordinates P.pairCoordinates Q.pairCoordinates).inclusion

theorem productCartanInclusion_components
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) :
    productComplexificationLieEquiv g h (productCartanInclusion P Q D) =
      (P.inclusion (productCoordinateTangentEquiv A₁ A₂ D).1,
        Q.inclusion (productCoordinateTangentEquiv A₁ A₂ D).2) := by
  change productComplexificationLieEquiv g h
    ((productComplexificationLieEquiv g h).symm
      ((productPairCoordinates P.pairCoordinates Q.pairCoordinates).inclusion D)) = _
  rw [LieEquiv.apply_symm_apply]
  rfl

theorem productCartanInclusion_injective : Function.Injective (productCartanInclusion P Q) := by
  have hi : Function.Injective (productPairCoordinates P.pairCoordinates Q.pairCoordinates).inclusion := by
    intro D E he
    apply (productCoordinateTangentEquiv A₁ A₂).injective
    apply Prod.ext
    · apply P.injective_inclusion
      have hf := congrArg Prod.fst he
      change P.inclusion (productCoordinateTangentEquiv A₁ A₂ D).1 =
        P.inclusion (productCoordinateTangentEquiv A₁ A₂ E).1 at hf
      exact hf
    · apply Q.injective_inclusion
      have hf := congrArg Prod.snd he
      change Q.inclusion (productCoordinateTangentEquiv A₁ A₂ D).2 =
        Q.inclusion (productCoordinateTangentEquiv A₁ A₂ E).2 at hf
      exact hf
  exact (productComplexificationLieEquiv g h).symm.injective.comp hi

theorem productCartanInclusion_range :
    (productCartanInclusion P Q).range =
      complexifiedLieSubalgebra (fixedLieSubalgebra (productCartanTheta P.theta Q.theta)) := by
  ext z
  constructor
  · rintro ⟨D, rfl⟩
    apply (product_complexified_fixed_iff P.theta Q.theta _).mpr
    have hc := productCartanInclusion_components P Q D
    change (productComplexificationLieEquiv g h (productCartanInclusion P Q D)).1 ∈
        complexifiedLieSubalgebra (fixedLieSubalgebra P.theta) ∧
      (productComplexificationLieEquiv g h (productCartanInclusion P Q D)).2 ∈
        complexifiedLieSubalgebra (fixedLieSubalgebra Q.theta)
    rw [hc]
    constructor
    · rw [← P.range_eq_fixed]
      exact ⟨(productCoordinateTangentEquiv A₁ A₂ D).1, rfl⟩
    · rw [← Q.range_eq_fixed]
      exact ⟨(productCoordinateTangentEquiv A₁ A₂ D).2, rfl⟩
  · intro hz
    obtain ⟨h₁, h₂⟩ := (product_complexified_fixed_iff P.theta Q.theta z).mp hz
    rw [← P.range_eq_fixed] at h₁
    rw [← Q.range_eq_fixed] at h₂
    obtain ⟨D₁, hD₁⟩ := h₁
    obtain ⟨D₂, hD₂⟩ := h₂
    refine ⟨(productCoordinateTangentEquiv A₁ A₂).symm (D₁, D₂), ?_⟩
    apply (productComplexificationLieEquiv g h).injective
    change productComplexificationLieEquiv g h
      (productCartanInclusion P Q ((productCoordinateTangentEquiv A₁ A₂).symm (D₁, D₂))) =
        productComplexificationLieEquiv g h z
    have hc := productCartanInclusion_components P Q ((productCoordinateTangentEquiv A₁ A₂).symm (D₁, D₂))
    rw [hc, (productCoordinateTangentEquiv A₁ A₂).apply_symm_apply]
    exact Prod.ext hD₁ hD₂

end ClassicalFPP
