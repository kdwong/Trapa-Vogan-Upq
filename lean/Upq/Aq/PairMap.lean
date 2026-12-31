import Upq.Connected
import ClassicalFPP.PairCoordinateAdjointTransport

/-! # Restriction of representations by a morphism of connected pairs -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
namespace Upq.Aq
variable {C B g h : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates C g} {M : GKCoordinates B h}

structure PairMap (P : GKCoordinates C g) (M : GKCoordinates B h) where
  coordinate : B →ₐc[ℂ] C
  lie : g →ₗ⁅ℂ⁆ h
  compatibility : ∀ D, lie (P.inclusion D) = M.inclusion (coordinateTangentMap coordinate D)

def PairMap.restrict [Rp : P.Presentation] [R : M.Presentation] (a : PairMap P M) (hp : ConnectedPair P) :
    Representations.{0} M ⥤ Representations.{0} P :=
  letI := finiteTangent P
  pairCoordinateTransportFunctor M P a.coordinate a.lie a.compatibility
    (pairCoordinate_adjoint_of_connected M P a.coordinate a.lie Rp.separates hp
      R.adjoint_differential Rp.adjoint_differential a.compatibility) Rp.separates

namespace PairMap
variable [Rp : P.Presentation] [R : M.Presentation] (a : PairMap P M) (hp : ConnectedPair P)

theorem action (X : Representations.{0} M) (x : g) (v : X.V) :
    ((a.restrict hp).obj X).action x v = X.action (a.lie x) v := rfl

instance : (a.restrict hp).Additive where
  map_add := hom_ext (LinearMap.ext fun _ ↦ rfl)

instance : (a.restrict hp).PreservesMonomorphisms where
  preserves f _ := mono_of_injective _ (injective_of_mono f)

instance : (a.restrict hp).PreservesEpimorphisms where
  preserves f _ := epi_of_surjective _ (surjective_of_epi f)

instance : (a.restrict hp).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (by
    intro T h
    apply shortComplex_exact_of_range
    exact (shortComplex_exact_iff_range T).mp h)

end PairMap
end Upq.Aq
end
