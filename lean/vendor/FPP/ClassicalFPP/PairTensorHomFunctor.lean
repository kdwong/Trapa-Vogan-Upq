import ClassicalFPP.PairTensorAdjunction
import Mathlib.CategoryTheory.Linear.Yoneda

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations
universe u
variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] (hC : AlgebraicPointsSeparate C)
  (X T : Representations.{u} P) [FiniteDimensional ℂ T.V]

/-- Tensor transposition is natural in the target of equivariant Hom. -/
def tensorRightHomIso :
    (linearCoyoneda ℂ _).obj (Opposite.op (tensorProduct X T hC)) ≅
      tensorRight (finiteDualModule hC T) hC ⋙ (linearCoyoneda ℂ _).obj (Opposite.op X) :=
  NatIso.ofComponents (fun Y ↦ (tensorDualHomLinearEquiv hC T X Y).toModuleIso) (by
    intro Y Z a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    have h := (tensorDualAdjunction hC T).homEquiv_naturality_right f a
    rw [tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv] at h
    exact h)

theorem tensorRightHomIso_hom_app (Y : Representations.{u} P) (f : tensorProduct X T hC ⟶ Y) :
    ((tensorRightHomIso hC X T).hom.app Y).hom f = (tensorDualAdjunction hC T).homEquiv X Y f := by
  rw [tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end ClassicalFPP.Representations
