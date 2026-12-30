import SharedGK.ParabolicPairs.InductionPairs
import ClassicalFPP.ProductAdjointAction
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.PairHeckeRestriction

/-! The original complexified Lie algebra with a closed compact subgroup. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
  (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

/-- Restrict the compact action by a quotient of coordinate algebras,
keeping the entire complexified Lie algebra. -/
def compactPair : GKCoordinates B (G) where
  inclusion := P.inclusion.comp (coordinateTangentMap u)
  adjoint := letI := P.adjoint
    Corestrict (M := G) u.toCoalgHom

local notation "O" => compactPair P u

def restriction : GKCoordinates.CompactRestriction P.pairCoordinates (O) where
  coordinate := u
  tangent := coordinateTangentMap u
  inclusion_eq := rfl
  tangent_eq D := (coordinateTangentMap_functional u D).symm
  adjoint_eq := rfl

theorem compact_injective (hu : Function.Surjective u) : Function.Injective (O).inclusion := by
  intro X Y he
  have h : coordinateTangentMap u X = coordinateTangentMap u Y := P.injective_inclusion he
  apply tangentFunctional_injective
  ext b
  obtain ⟨a,rfl⟩ := hu b
  have ht := congrArg (fun D ↦ tangentFunctional (C) D a) h
  rw [coordinateTangentMap_functional,coordinateTangentMap_functional] at ht
  exact ht

theorem compact_bracket : EnvelopingCoaction.PreservesBracket (O).adjoint :=
  corestrict_preserves_bracket P.adjoint P.preservesBracket u

theorem compact_differential (D : AlgebraicGroupLieAlgebra ℂ B) (Y : G) :
    LinearMap.tensorComponent (tangentFunctional B D) ((O).adjoint.coact Y) =
      ⁅(O).inclusion D,Y⁆ := by
  change LinearMap.tensorComponent (tangentFunctional B D)
    (TensorProduct.map LinearMap.id u.toCoalgHom.toLinearMap (P.adjoint.coact Y)) = _
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply,← coordinateTangentMap_functional]
  exact P.adjoint_differential (coordinateTangentMap u D) Y

/-- The algebraic pair on the complex points of the compact subgroup. -/
@[instance_reducible] def compactPresentation [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (hu : Function.Surjective u)
    (hr : IsLinearlyReductive.{0} B) : (O).Presentation := by
  letI : Algebra.FiniteType ℂ B := Algebra.FiniteType.of_surjective u.toAlgHom hu
  let X := ABPTV.of_pair (O) hr (compact_injective P u hu) (compact_bracket P u)
    (compact_differential P u) ((O).inclusion_conjugateTangent (compact_bracket P u)
      (compact_differential P u) (LieAlgebra.center_eq_bot (R := ℂ) (L := G)))
  exact ABPTV.present X (O) rfl rfl

end ClassicalFPP.OrdinaryGrading
