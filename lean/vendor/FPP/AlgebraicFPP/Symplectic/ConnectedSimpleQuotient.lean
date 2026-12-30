import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.LieSurjectiveSection

/-! Nonzero maps into an irreducible module with connected compact group. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B g V : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [AddCommGroup V] [Module ℂ V]

theorem lie_surjective_of_simple (M : Representations P)
    (hp : RationalComodule.AlgebraicPointsSeparate B) (hc : ∀ x : B, x * x = x → x = 0 ∨ x = 1)
    (hi : M.IsIrreducible) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (f : V →ₗ[ℂ] M.V) (hf : f ≠ 0) (hL : ∀ x v, f (d x v) = M.action x (f v)) :
    Function.Surjective f := by
  letI : LieRingModule g M.V := LieRingModule.compLieHom M.V M.action
  letI : LieModule ℂ g M.V := LieModule.compLieHom M.V M.action
  letI : LieModule.IsIrreducible ℂ g M.V :=
    M.lieIrreducible_of_connected hp hc hi
  letI : LieRingModule g V := LieRingModule.compLieHom V d
  letI : LieModule ℂ g V := LieModule.compLieHom V d
  let φ : V →ₗ⁅ℂ,g⁆ M.V := { toLinearMap := f, map_lie' := fun {x v} ↦ hL x v }
  have hφ : φ ≠ 0 := fun h ↦ hf (congrArg LieModuleHom.toLinearMap h)
  exact nonzero_lieModuleHom_to_irreducible_surjective φ hφ

end ClassicalFPP.Representations
