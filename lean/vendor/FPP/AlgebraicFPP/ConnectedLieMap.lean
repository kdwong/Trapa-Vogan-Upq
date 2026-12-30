import AlgebraicFPP.Symplectic.ConnectedSimpleQuotient
import ClassicalFPP.RationalConnectedIntertwiners
import SharedGK.Modules.Basic

/-! Nonzero Lie intertwiners between simple representations of a connected pair give isomorphisms of the pair representations. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [R : P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1)
open CategoryTheory Representations

include hc R in
theorem iso_of_nonzero_lie_map (X Y : Representations.{0} P)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (f : X.V →ₗ[ℂ] Y.V) (hf : f ≠ 0)
    (h : ∀ x v, f (X.action x v) = Y.action x (f v)) :
    Nonempty (X ≅ Y) := by
  letI := X.coaction
  letI := Y.coaction
  have hi : X.Intertwines Y f := by
    refine ⟨h,Eq.symm (colinear_of_lieIntertwining_of_connected R.separates hc f ?_)⟩
    intro D v
    have he := h (P.inclusion D) v
    rw [X.differential,Y.differential] at he
    exact he
  have hs := Y.lie_surjective_of_simple R.separates hc hY X.action f hf h
  refine ⟨isoOfBijective (ofMap f hi) ⟨?_,hs⟩⟩
  letI : LieRingModule g X.V := LieRingModule.compLieHom X.V X.action
  letI : LieModule ℂ g X.V := LieModule.compLieHom X.V X.action
  letI : LieModule.IsIrreducible ℂ g X.V := X.lieIrreducible_of_connected R.separates hc hX
  letI : LieRingModule g Y.V := LieRingModule.compLieHom Y.V Y.action
  letI : LieModule ℂ g Y.V := LieModule.compLieHom Y.V Y.action
  let T : X.V →ₗ⁅ℂ,g⁆ Y.V := { toLinearMap := f, map_lie' := fun {x v} ↦ h x v }
  have hk : T.ker = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top T.ker).resolve_right (by
    intro he
    apply hf
    ext v
    have hv : v ∈ T.ker := by rw [he]; exact LieSubmodule.mem_top v
    exact hv)
  exact LinearMap.ker_eq_bot.mp (congrArg LieSubmodule.toSubmodule hk)

end ClassicalFPP.CompactFactor
