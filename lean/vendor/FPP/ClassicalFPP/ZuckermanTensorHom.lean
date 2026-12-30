import ClassicalFPP.ZuckermanTensorReciprocity
import ClassicalFPP.PairTensorHomFunctor

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations
universe u
variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (X : Representations.{u} P)

local notation "Res" => restrictCompactFunctor r
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "T₀" => restrictCompact r T
local notation "X₀" => restrictCompact r X
local notation "XT" => tensorProduct X T hC
local instance zuckermanHomRestrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "G₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op X)
local notation "L" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op (X₀))
local notation "L'" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op (restrictCompact r (XT)))
local notation "p" => zuckermanTensorDualIso r hC hB T hP
local notation "e" => restrictCompactTensorIso r hC hB T

/-- The restricted tensor source is identified before transposing equivariant maps. -/
def zuckermanRestrictedTensorHomIso : (L') ≅ (G₀) ⋙ (L) :=
  (linearCoyoneda ℂ _).mapIso ((e).app X).op.symm ≪≫ tensorRightHomIso hB (X₀) (T₀)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor projection commutes with the Zuckerman Hom isomorphism as a square of functors. -/
theorem zuckermanTensorHomIso_square (Y : Representations.{u} Q) :
    (tensorRightHomIso hC X T).hom.app ((Γ).obj Y) ≫
        (F).map ((p).hom.app Y) ≫ (zuckermanHomIso r hP X).hom.app ((G₀).obj Y) =
      (zuckermanHomIso r hP (XT)).hom.app Y ≫ (zuckermanRestrictedTensorHomIso r hC hB T X).hom.app Y := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  let a := restrictCompactZuckermanAdjunction r hP
  change (a.homEquiv X ((G₀).obj Y)).symm
      (((tensorRightHomIso hC X T).hom.app ((Γ).obj Y)).hom f ≫ (p).hom.app Y) =
    ((tensorRightHomIso hB (X₀) (T₀)).hom.app Y).hom
      ((e).inv.app X ≫ (a.homEquiv (XT) Y).symm f)
  rw [tensorRightHomIso_hom_app, tensorRightHomIso_hom_app]
  exact zuckermanTensorDualIso_reciprocity r hC hB T hP X Y f

end ClassicalFPP.Representations
