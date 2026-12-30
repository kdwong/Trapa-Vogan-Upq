import ClassicalFPP.SectionFourOriginalCompactConnected
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.ComplexPointFamily

noncomputable section

open Matrix TauCeti TauCeti.GeneralLinear Langlands.AlgebraicGeometry
open Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
local notation "K₀" => compactSymplecticCoordinateAlgebra n
local notation "K" => ℂ ⊗[ℝ] K₀

private local instance compactOriginalRealCoordinateFree : Module.Free ℝ K₀ :=
  Module.Free.of_divisionRing ℝ K₀

private local instance compactOriginalRealCoordinateFlat : Module.Flat ℝ K₀ :=
  Module.Flat.of_free

/-- The real coordinate algebra of the original compact symplectic group is
smooth, by descent from the determinant localization defining `GLₙ`. -/
theorem compactOriginalRealCoordinate_smooth : Algebra.Smooth ℝ K₀ := by
  letI : Algebra.Smooth ℂ (MatrixMonoid.CoordinateRing ℂ (Fin n)) :=
    ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth (MatrixMonoid.CoordinateRing ℂ (Fin n))
      (CoordinateRing ℂ n) :=
    Algebra.Smooth.of_isLocalization_Away
      (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det
  letI : Algebra.Smooth ℂ (CoordinateRing ℂ n) :=
    Algebra.Smooth.comp ℂ (MatrixMonoid.CoordinateRing ℂ (Fin n)) (CoordinateRing ℂ n)
  letI : Algebra.Smooth ℂ (coordinateHopfAlgebra ℂ n) :=
    Algebra.Smooth.of_equiv (coordinateHopfAlgebraAlgEquiv ℂ n)
  letI : Algebra.Smooth ℂ K :=
    Algebra.Smooth.of_equiv (compactGeneralLinearCoordinateEquiv n)
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat ℂ

/-- The real coordinate algebra of the original compact symplectic group is
integral because its complexification is integral. -/
theorem compactOriginalRealCoordinate_isDomain : IsDomain K₀ := by
  letI := compactOriginalCoordinate_isDomain n
  exact Function.Injective.isDomain
    (Algebra.TensorProduct.includeRight : K₀ →ₐ[ℝ] K)
    (Algebra.TensorProduct.includeRight_injective
      (RingHom.injective (algebraMap ℝ ℂ)))

/-- All real algebraic points of the original compact symplectic group
separate its real coordinate functions. -/
theorem compactOriginalRealPoint_separating (a b : K₀)
    (h : ∀ p : K₀ →ₐ[ℝ] ℝ, p a = p b) : a = b := by
  letI := compactOriginalRealCoordinate_smooth n
  letI := compactOriginalRealCoordinate_isDomain n
  apply sub_eq_zero.mp
  exact eq_zero_of_forall_realAlgHom_of_smooth
    (1 : WithConv (K₀ →ₐ[ℝ] ℝ)).ofConv (a - b)
    (fun p ↦ by rw [map_sub, h p, sub_self])

/-- The complexifications of all real points separate the coordinate
algebra of the original compact symplectic group. -/
theorem compactOriginalRealPoints_separating :
    SeparatingPointFamily (fun p : K₀ →ₐ[ℝ] ℝ ↦ complexPoint K₀ p) :=
  (complexPointFamily_separating_iff (fun p : K₀ →ₐ[ℝ] ℝ ↦ p)).mpr
    (compactOriginalRealPoint_separating n)

end ClassicalFPP.SectionFour
