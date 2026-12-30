import SharedGK.Modules.Structure
import SharedGK.Modules.Subpairs
import ClassicalFPP.RelativeProjectionData

/-! Normalized induction from the projection of a presented parabolic pair. -/

noncomputable section
open LieAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace ClassicalFPP.SectionFour

universe u

/-- The adjoint equivariance and infinitesimal equations required by
the relative induction construction follow from the given algebraic pairs. -/
def relativeDataFromPresentation {A B g l : Type u}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieRing l] [LieAlgebra ℂ l]
    (P : GKCoordinates A g) [P.Presentation] (K : GKCoordinates B l) [RK : K.Presentation]
    (O : GKCoordinates B g) [RO : O.Presentation] (r : GKCoordinates.CompactRestriction P O)
    (S : LieSubalgebra ℂ g) (Q : GKCoordinates B S) [RQ : Q.Presentation]
    (hi : S.incl.comp Q.inclusion = O.inclusion)
    (ha : (S.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      O.adjoint.coact.comp S.incl.toLinearMap)
    (p : S →ₗ⁅ℂ⁆ l) (hpi : p.comp Q.inclusion = K.inclusion)
    (hpa : (p.toLinearMap.rTensor B).comp Q.adjoint.coact =
      K.adjoint.coact.comp p.toLinearMap) : RelativeNormalizedInductionData P K :=
  relativeDataOfProjection P K O r S Q hi ha p hpi hpa
    RO.preservesBracket RQ.preservesBracket RQ.adjoint_differential
    RK.preservesBracket RK.adjoint_differential

end ClassicalFPP.SectionFour
