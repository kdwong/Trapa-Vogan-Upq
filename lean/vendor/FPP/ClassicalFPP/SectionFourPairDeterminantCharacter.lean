import ClassicalFPP.SectionFourCharacterTwistForms
import SharedGK.CharacterTwists.Determinant
import ClassicalFPP.HermitianDeterminant

noncomputable section

set_option backward.isDefEq.respectTransparency false

open HopfAlgebra TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

variable (E : Representations.{u} P) [FiniteDimensional ℂ E.V]

/-- Every determinant power of a Hermitian finite-dimensional joint module
is unitary for the original pair conjugation. The form may be indefinite. -/
theorem pairDeterminantCharacter_unitary (γ : PairConjugation P)
    (H : E.InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate) (n : ℕ) :
    (pairDeterminantCharacter E n).IsUnitary γ := by
  constructor
  · intro x
    have h := trace_eq_conj_of_adjoint H.toForm hH.1 (E.action x)
      (-E.action (γ.lie x)) (H.lieInvariant x)
    rw [map_neg] at h
    have ht : LinearMap.trace ℂ E.V (E.action (γ.lie x)) =
        -conj (LinearMap.trace ℂ E.V (E.action x)) := neg_eq_iff_eq_neg.mp h
    change (n : ℂ) * LinearMap.trace ℂ E.V (E.action (γ.lie x)) =
      -conj ((n : ℂ) * LinearMap.trace ℂ E.V (E.action x))
    rw [ht, map_mul, map_natCast, mul_neg]
  · intro p
    have h := det_atPoint_conjugate_mul E.coaction γ.coordinate H.toForm hH.1 H.compactInvariant p
    rw [det_atPoint, det_atPoint] at h
    change conj ((γ.coordinate.point p).ofConv (pairDeterminantCoefficient E)) *
      p.ofConv (pairDeterminantCoefficient E) = 1 at h
    change conj ((γ.coordinate.point p).ofConv (pairDeterminantCoefficient E ^ n)) *
      p.ofConv (pairDeterminantCoefficient E ^ n) = 1
    rw [map_pow, map_pow, map_pow, ← mul_pow]
    change (conj ((γ.coordinate.point p).ofConv (pairDeterminantCoefficient E)) *
      p.ofConv (pairDeterminantCoefficient E)) ^ n = 1
    rw [h, one_pow]

end ClassicalFPP.SectionFour
