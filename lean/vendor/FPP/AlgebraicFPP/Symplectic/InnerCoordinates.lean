import ClassicalFPP.OrdinaryOppositeTransport
import ClassicalFPP.PointTangentConjugation

/-! The automorphism of the coordinate algebra induced by a compact point. -/

noncomputable section
open WithConv ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFour

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]

private theorem pointConjugation_inverse (hA : AlgebraicPointsSeparate A)
    (p : WithConv (A →ₐ[ℂ] ℂ)) :
    (pointConjugation p).comp (pointConjugation p⁻¹) = AlgHom.id ℂ A := by
  ext a
  apply hA
  intro q
  have h' : toConv ((q.comp (pointConjugation p)).comp (pointConjugation p⁻¹)) =
      toConv q := by
    calc
      _ = p⁻¹ * toConv (q.comp (pointConjugation p)) * p⁻¹⁻¹ :=
        point_comp_pointConjugation p⁻¹ _
      _ = p⁻¹ * (p * toConv q * p⁻¹) * p⁻¹⁻¹ := by
        exact congrArg (fun t : WithConv (A →ₐ[ℂ] ℂ) ↦ p⁻¹ * t * p⁻¹⁻¹)
          (point_comp_pointConjugation p (toConv q))
      _ = toConv q := by simp [mul_assoc]
  exact congrArg (fun k : WithConv (A →ₐ[ℂ] ℂ) ↦ k.ofConv a) h'

/-- The actual Hopf algebra automorphism induced by a compact point. -/
def innerCoordinateEquiv (hA : AlgebraicPointsSeparate A) (p : WithConv (A →ₐ[ℂ] ℂ)) :
    A ≃ₐc[ℂ] A := by
  let E := AlgEquiv.ofAlgHom (pointConjugation p) (pointConjugation p⁻¹)
    (pointConjugation_inverse hA p) (by
      simpa only [inv_inv] using pointConjugation_inverse hA p⁻¹)
  let f : WithConv (A →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ) :=
    { toFun := fun q ↦ p * q * p⁻¹
      map_one' := by simp
      map_mul' := fun q q' ↦ by simp [mul_assoc] }
  exact bialgEquivOfPointMultiplication E hA f
    (fun q ↦ congrArg WithConv.ofConv (point_comp_pointConjugation p q).symm)

theorem innerCoordinateEquiv_point (hA : AlgebraicPointsSeparate A) (p q : WithConv (A →ₐ[ℂ] ℂ)) :
    toConv (q.ofConv.comp (innerCoordinateEquiv hA p).toAlgEquiv.toAlgHom) = p * q * p⁻¹ :=
  point_comp_pointConjugation p q

theorem innerCoordinateEquiv_tangent (hA : AlgebraicPointsSeparate A) (p : WithConv (A →ₐ[ℂ] ℂ))
    (D : AlgebraicGroupLieAlgebra ℂ A) :
    coordinateTangentMap (innerCoordinateEquiv hA p).toBialgHom D = conjugateTangent p D := by
  have h := coordinateTangentMap_conjugateInclusion hA p (BialgHom.id ℂ A) (BialgHom.id ℂ A)
    (innerCoordinateEquiv hA p).toBialgHom (by
      intro q
      change p * toConv q =
        toConv (q.comp (innerCoordinateEquiv hA p).toAlgEquiv.toAlgHom) * p
      rw [innerCoordinateEquiv_point]
      simp only [mul_assoc, inv_mul_cancel, mul_one]) D
  simpa only [coordinateTangentMap_id, LieHom.id_apply] using h

end ClassicalFPP.SectionFour
