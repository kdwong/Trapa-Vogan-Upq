import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.LeviProjections
import SharedGK.CompactFunctors.CompactRestriction

/-! Restriction from the compact group to the compact Levi. -/

noncomputable section
open Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)

/-- The compact Levi acts on the ambient Lie algebra by restriction. -/
def compactMap : (restricted Q hb).CompactMap (ambient P ha) where
  hom := pointPullback Q.restriction
  coordinate := Q.restriction
  pullback _ := rfl
  tangent := Q.compactInclusion
  embedding := Q.ambient_inclusion
  differential Y := (Q.compact_differential Y).symm
  adjoint k := by
    apply LinearMap.ext
    intro x
    let _ := P.adjoint
    change LinearMap.tensorComponent k.ofConv.toLinearMap (Q.ambientPair.adjoint.coact x) =
      LinearMap.tensorComponent (k.ofConv.comp Q.restriction.toAlgHom).toLinearMap
        (P.adjoint.coact x)
    rw [Q.ambient_adjoint, TauCeti.Comodule.corestrict_coact_apply,
      LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl

/-- The restriction map on points is a monomorphism since the restriction
of regular functions is surjective. -/
theorem compactMap_injective : Function.Injective (compactMap Q ha hb).hom := by
  intro x y e
  apply WithConv.ext
  apply AlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := Q.restriction_surjective b
  exact congrArg (fun k : Points (ℂ ⊗[ℝ] A₀) ↦ k.ofConv a) e

end ClassicalFPP.ABPTV
