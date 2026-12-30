import ClassicalFPP.PointTangentConjugation

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.GKCoordinates

variable {C g h : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates C g} {Q : GKCoordinates C h}
  (j : h →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)
  (hinc : j.comp Q.inclusion = P.inclusion)
  (hco : (j.toLinearMap.rTensor C).comp Q.adjoint.coact =
    P.adjoint.coact.comp j.toLinearMap)

include j hj hinc hco in
/-- The differentiated adjoint action restricts along an injective inclusion of pairs. -/
theorem subpair_adjoint_differential
    (hP : letI := P.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : g),
        coactComponent (tangentFunctional C D) x = ⁅P.inclusion D, x⁆) :
    letI := Q.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : h),
      coactComponent (tangentFunctional C D) x = ⁅Q.inclusion D, x⁆ := by
  let _ := P.adjoint
  let _ := Q.adjoint
  let f : Hom ℂ C h g := ⟨j.toLinearMap, hco⟩
  intro D x
  apply hj
  have hd := (differential_natural D f x).symm
  have hi : j (Q.inclusion D) = P.inclusion D := DFunLike.congr_fun hinc D
  change j (coactComponent (tangentFunctional C D) x) =
    coactComponent (tangentFunctional C D) (j x) at hd
  rw [hd, hP, ← hi, LieHom.map_lie]

include j hj hinc hco in
/-- Point covariance of the tangent inclusion passes to an injective subpair. -/
theorem subpair_inclusion_conjugateTangent
    (hP : ∀ (p : WithConv (C →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ C),
      atPoint p.ofConv P.adjoint (P.inclusion D) = P.inclusion (conjugateTangent p D))
    (p : WithConv (C →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ C) :
    atPoint p.ofConv Q.adjoint (Q.inclusion D) = Q.inclusion (conjugateTangent p D) := by
  apply hj
  have hi (D' : AlgebraicGroupLieAlgebra ℂ C) : j (Q.inclusion D') = P.inclusion D' :=
    DFunLike.congr_fun hinc D'
  calc
    _ = atPoint p.ofConv P.adjoint (j (Q.inclusion D)) :=
      (atPoint_natural p.ofConv j.toLinearMap hco (Q.inclusion D)).symm
    _ = P.inclusion (conjugateTangent p D) := by rw [hi, hP]
    _ = _ := (hi (conjugateTangent p D)).symm

end ClassicalFPP.GKCoordinates
