import ClassicalFPP.SectionFiveSymplecticPointSeparation
import ClassicalFPP.SectionFiveQuaternionicCompactEquivalence
import ClassicalFPP.SectionFiveQuaternionicCompactInclusion
import ClassicalFPP.ProductCoordinateTensor

/-! Complex points separate the original quaternionic compact coordinate algebras. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

theorem quaternionicCompactAlgebraicPointsSeparate (r : ℕ) :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra r) := by
  let e := (quaternionicCompactSymplecticHopfEquiv r).toAlgEquiv
  intro a b h
  apply e.symm.injective
  apply symplecticCoordinateAlgebraicPointsSeparate r
  intro f
  exact h (f.comp e.symm.toAlgHom)

private theorem tensor_points_separate {A B : Type*}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    (hA : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B) :
    AlgebraicPointsSeparate (A ⊗[ℂ] B) := by
  have he (f : A →ₐ[ℂ] ℂ) (g : B →ₐ[ℂ] ℂ) (t : A ⊗[ℂ] B) :
      f (LinearMap.tensorComponent g.toLinearMap t) =
        Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _) t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [LinearMap.tensorComponent_tmul, mul_comm]
  intro a b h
  apply tensor_eq_of_algebraicPoints hB
  intro g
  apply hA
  intro f
  rw [he, he]
  exact h _

theorem quaternionicCompactProductAlgebraicPointsSeparate (p q : ℕ) :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) := by
  let e := productCoordinateTensorEquiv
    (quaternionicCompactCoordinateAlgebra p) (quaternionicCompactCoordinateAlgebra q)
  intro a b h
  apply e.symm.injective
  apply tensor_points_separate (quaternionicCompactAlgebraicPointsSeparate p)
    (quaternionicCompactAlgebraicPointsSeparate q)
  intro f
  exact h (f.comp e.symm.toAlgHom)

end ClassicalFPP.SectionFive
