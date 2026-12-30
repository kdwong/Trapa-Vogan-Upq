import ClassicalFPP.ProductLieComparison
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ProductSplitCartan
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.QuadraticForm.Prod

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP

variable {g h : Type*} [LieRing g] [LieAlgebra ℝ g] [LieRing h] [LieAlgebra ℝ h]

/-- The componentwise involution on the original product Lie algebra. -/
def productCartanTheta (θ : g ≃ₗ⁅ℝ⁆ g) (φ : h ≃ₗ⁅ℝ⁆ h) :
    (g × h) ≃ₗ⁅ℝ⁆ (g × h) where
  __ := θ.toLinearEquiv.prodCongr φ.toLinearEquiv
  map_lie' {x y} := Prod.ext (θ.map_lie x.1 y.1) (φ.map_lie x.2 y.2)

/-- Both the compact and noncompact eigenspaces split into the factor eigenspaces. -/
theorem productCartanTheta_eigenspace (θ : g ≃ₗ⁅ℝ⁆ g) (φ : h ≃ₗ⁅ℝ⁆ h) (r : ℝ) :
    Module.End.eigenspace (productCartanTheta θ φ).toLinearMap r =
      (Module.End.eigenspace θ.toLinearMap r).prod
        (Module.End.eigenspace φ.toLinearMap r) := by
  ext x
  simp only [Module.End.mem_eigenspace_iff, Submodule.mem_prod]
  exact Prod.ext_iff

variable [FiniteDimensional ℝ g] [FiniteDimensional ℝ h]

theorem cartanForm_product_apply (θ : g ≃ₗ⁅ℝ⁆ g) (φ : h ≃ₗ⁅ℝ⁆ h) (x y : g × h) :
    cartanForm (productCartanTheta θ φ) x y =
      cartanForm θ x.1 y.1 + cartanForm φ x.2 y.2 := by
  change -killingForm ℝ (g × h) x (θ y.1, φ y.2) =
    -killingForm ℝ g x.1 (θ y.1) + -killingForm ℝ h x.2 (φ y.2)
  rw [killingForm_product_apply, neg_add]

variable [IsSemisimple ℝ g] [IsSemisimple ℝ h]

instance productRealLieSemisimple : IsSemisimple ℝ (g × h) := by
  let : IsKilling ℝ (g × h) := isKilling_prod
  infer_instance

/-- The product of the original Cartan involutions is again a Cartan involution. -/
theorem isCartanInvolution_product (θ : g ≃ₗ⁅ℝ⁆ g) (φ : h ≃ₗ⁅ℝ⁆ h)
    (hθ : IsCartanInvolution θ) (hφ : IsCartanInvolution φ) :
    IsCartanInvolution (productCartanTheta θ φ) := by
  refine ⟨fun x => Prod.ext (hθ.1 x.1) (hφ.1 x.2), ?_⟩
  have he : (cartanForm (productCartanTheta θ φ)).toQuadraticMap =
      (cartanForm θ).toQuadraticMap.prod (cartanForm φ).toQuadraticMap := by
    ext x
    exact cartanForm_product_apply θ φ x x
  rw [he]
  exact hθ.2.prod hφ.2

end ClassicalFPP
