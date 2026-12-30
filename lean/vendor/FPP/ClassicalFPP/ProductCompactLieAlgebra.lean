import ClassicalFPP.ProductAdjointAction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

private def lieEquivProd {g h k l : Type*}
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [LieRing k] [LieAlgebra ℂ k] [LieRing l] [LieAlgebra ℂ l]
    (E : g ≃ₗ⁅ℂ⁆ h) (F : k ≃ₗ⁅ℂ⁆ l) : (g × k) ≃ₗ⁅ℂ⁆ (h × l) where
  __ := E.toLinearEquiv.prodCongr F.toLinearEquiv
  map_lie' {x y} := Prod.ext (E.map_lie x.1 y.1) (F.map_lie x.2 y.2)

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]

/-- The compact tangent algebra is the compact subalgebra of the original pair. -/
def compactTangentEquiv (P : CartanPair A₁ g) :
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁) ≃ₗ⁅ℂ⁆ P.k :=
  (LieEquiv.ofInjective P.inclusion P.injective_inclusion).trans
    (LieEquiv.ofEq P.inclusion.range P.k (congrArg SetLike.coe P.range_eq_fixed))

theorem compactTangentEquiv_apply (P : CartanPair A₁ g)
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)) :
    (compactTangentEquiv P D : ℂ ⊗[ℝ] g) = P.inclusion D := rfl

variable (P : CartanPair A₁ g) (Q : CartanPair A₂ h)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The compact Lie algebra of the original product is the product of the
original compact factor Lie algebras. -/
def productCompactLieEquiv : (productCartanPair P Q).k ≃ₗ⁅ℂ⁆ (P.k × Q.k) :=
  (compactTangentEquiv (productCartanPair P Q)).symm.trans
    ((productCoordinateTangentEquiv A₁ A₂).trans
      (lieEquivProd (compactTangentEquiv P) (compactTangentEquiv Q)))

theorem productCompactLieEquiv_tangent
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) :
    productCompactLieEquiv P Q (compactTangentEquiv (productCartanPair P Q) D) =
      (compactTangentEquiv P (productCoordinateTangentEquiv A₁ A₂ D).1,
        compactTangentEquiv Q (productCoordinateTangentEquiv A₁ A₂ D).2) := by
  change lieEquivProd (compactTangentEquiv P) (compactTangentEquiv Q)
    (productCoordinateTangentEquiv A₁ A₂
      ((compactTangentEquiv (productCartanPair P Q)).symm
        (compactTangentEquiv (productCartanPair P Q) D))) = _
  rw [LieEquiv.symm_apply_apply]
  rfl

/-- The compact equivalence is the restriction of the original ambient
complexification equivalence. -/
theorem productCompactLieEquiv_apply (x : (productCartanPair P Q).k) :
    ((productCompactLieEquiv P Q x).1.val, (productCompactLieEquiv P Q x).2.val) =
      productComplexificationLieEquiv g h x.val := by
  obtain ⟨D, rfl⟩ := (compactTangentEquiv (productCartanPair P Q)).surjective x
  change ((productCompactLieEquiv P Q (compactTangentEquiv (productCartanPair P Q) D)).1.val,
    (productCompactLieEquiv P Q (compactTangentEquiv (productCartanPair P Q) D)).2.val) =
      productComplexificationLieEquiv g h (compactTangentEquiv (productCartanPair P Q) D).val
  rw [productCompactLieEquiv_tangent P Q D]
  change (P.inclusion (productCoordinateTangentEquiv A₁ A₂ D).1,
    Q.inclusion (productCoordinateTangentEquiv A₁ A₂ D).2) =
      productComplexificationLieEquiv g h (productCartanInclusion P Q D)
  exact (productCartanInclusion_components P Q D).symm

end ClassicalFPP
