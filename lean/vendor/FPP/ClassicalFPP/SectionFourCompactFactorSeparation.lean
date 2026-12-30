import ClassicalFPP.SectionFourCompactUnitaryCoordinates
import ClassicalFPP.SectionFourCompactPointSeparation

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

private theorem tensor_point_evaluation {A B : Type*}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    (p : A →ₐ[ℂ] ℂ) (q : B →ₐ[ℂ] ℂ) (t : A ⊗[ℂ] B) :
    p (LinearMap.tensorComponent q.toLinearMap t) =
      Algebra.TensorProduct.lift p q (fun _ _ ↦ Commute.all _ _) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [LinearMap.tensorComponent_tmul, mul_comm]

theorem compactUnitaryProductAlgebraicPointsSeparate (p q : ℕ) :
    AlgebraicPointsSeparate (UnitaryCompactCoordinateAlgebra p q) := by
  intro a b h
  apply tensor_eq_of_algebraicPoints (generalLinearAlgebraicPointsSeparate q)
  intro f
  apply generalLinearAlgebraicPointsSeparate p
  intro k
  rw [tensor_point_evaluation, tensor_point_evaluation]
  exact h _

theorem compactFactorAlgebraicPointsSeparate (p q : ℕ) (a : ℝ) (ha : 0 < a) :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a) := by
  let e := (compactFactorHopfEquiv p q a ha).toAlgEquiv
  intro x y h
  apply e.symm.injective
  apply compactUnitaryProductAlgebraicPointsSeparate p q
  intro f
  exact h (f.comp e.symm.toAlgHom)

end ClassicalFPP.SectionFour
