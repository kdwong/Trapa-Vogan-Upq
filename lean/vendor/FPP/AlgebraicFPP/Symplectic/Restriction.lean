import SharedGK.ParabolicPairs.InductionPairs
import SharedGK.HeckeAlgebras.PairRestrictionData
import ClassicalFPP.ProductAdjointAction

/-! Restriction of the group in an algebraic Cartan pair along a closed immersion. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open TauCeti.Comodule

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : GKCoordinates B (ℂ ⊗[ℝ] g)}
  (r : GKCoordinates.CompactRestriction P.pairCoordinates Q)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝒜" => ℂ ⊗[ℝ] A

/-- A closed immersion is injective on the tangent space at the identity. -/
theorem compactRestriction_injective (hs : Function.Surjective r.coordinate) :
    Function.Injective Q.inclusion := by
  intro X Y h
  rw [r.inclusion_eq] at h
  have e : r.tangent X = r.tangent Y := P.injective_inclusion h
  apply tangentFunctional_injective
  ext b
  obtain ⟨a, rfl⟩ := hs b
  exact (LinearMap.congr_fun (r.tangent_eq X) a).trans
    ((congrArg (fun Z ↦ tangentFunctional 𝒜 Z a) e).trans
      (LinearMap.congr_fun (r.tangent_eq Y) a).symm)

include r in
theorem compactRestriction_bracket : EnvelopingCoaction.PreservesBracket Q.adjoint := by
  let _ := P.adjoint
  have he : Q.adjoint = Corestrict (M := 𝔤) r.coordinate.toCoalgHom := by
    apply TauCeti.Comodule.ext
    exact r.adjoint_eq
  rw [he]
  exact corestrict_preserves_bracket P.adjoint P.preservesBracket r.coordinate

include r in
theorem compactRestriction_differential (D : AlgebraicGroupLieAlgebra ℂ B) (x : 𝔤) :
    LinearMap.tensorComponent (tangentFunctional B D) (Q.adjoint.coact x) =
      ⁅Q.inclusion D, x⁆ := by
  let _ := P.adjoint
  rw [r.adjoint_eq, LinearMap.comp_apply]
  change LinearMap.tensorComponent (tangentFunctional B D)
    (TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap (P.adjoint.coact x)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply, r.tangent_eq]
  change coactComponent (tangentFunctional 𝒜 (r.tangent D)) x = _
  rw [P.adjoint_differential, r.inclusion_eq]
  rfl

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]

/-- The algebraic pair on the original Lie algebra with the restricted
compact group. The same differential and the same adjoint action determine
the two compatibility conditions. -/
@[instance_reducible] def compactRestrictionPresentation [Algebra.FiniteType ℂ B] (hs : Function.Surjective r.coordinate)
    (hb : IsLinearlyReductive.{0} B) : Q.Presentation :=
  let br := compactRestriction_bracket r
  let df := compactRestriction_differential r
  let H := of_pair Q hb (compactRestriction_injective r hs) br df
    (Q.inclusion_conjugateTangent br df (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)))
  present H Q rfl rfl

end ClassicalFPP.ABPTV
