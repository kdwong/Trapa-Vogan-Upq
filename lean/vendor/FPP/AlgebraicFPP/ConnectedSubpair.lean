import AlgebraicFPP.ClosedCompactRestriction
import SharedGK.Modules.Subpairs
import ClassicalFPP.ConnectedLieSubspaces

/-! Restriction of a connected algebraic pair to a Lie subalgebra. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "B" => ℂ ⊗[ℝ] A
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

variable {F g : Type} [CommRing F] [HopfAlgebra ℂ F]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (P : GKCoordinates F g) [R : P.Presentation] (S : LieSubalgebra ℂ g)

/-- Over a connected compact algebraic group, any Lie subalgebra
containing the compact Lie algebra inherits the adjoint coaction. -/
theorem connected_subpair (hp : AlgebraicPointsSeparate F)
    (hc : ∀ e : F, e * e = e → e = 0 ∨ e = 1)
    (hi : ∀ D, P.inclusion D ∈ S) :
    ∃ Q : GKCoordinates F S, Nonempty Q.Presentation ∧
      ∀ D, (Q.inclusion D).val = P.inclusion D := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ F) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI := P.adjoint
  let M := lieStableSubcomoduleOfConnected hp hc S.toSubmodule (by
    intro D x hx
    change TauCeti.Comodule.coactComponent (tangentFunctional F D) x ∈ S
    rw [R.adjoint_differential]
    exact S.lie_mem (hi D) hx)
  let Q : GKCoordinates F S :=
    { inclusion :=
        { toFun := fun D ↦ ⟨P.inclusion D,hi D⟩
          map_add' := fun x y ↦ Subtype.ext (P.inclusion.map_add x y)
          map_smul' := fun c x ↦ Subtype.ext (P.inclusion.map_smul c x)
          map_lie' := Subtype.ext (P.inclusion.map_lie _ _) }
      adjoint := M.instComodule }
  have hi' : S.incl.comp Q.inclusion = P.inclusion := rfl
  have hm : (S.incl.toLinearMap.rTensor F).comp Q.adjoint.coact =
      P.adjoint.coact.comp S.incl.toLinearMap := M.subtype.map_coact
  exact ⟨Q,⟨R.subalgebra Q hi' hm⟩,fun _ ↦ rfl⟩

end ClassicalFPP.CompactFactor
