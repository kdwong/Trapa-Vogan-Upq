import SharedGK.Modules.Basic
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.RationalSemisimple

/-! A Lie-stable complement in an arbitrary rational representation of a connected linearly reductive group. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
variable {A V : Type} [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)] [c : TauCeti.Comodule ℂ A V]
  (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{0} A)
  (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
local notation "ρ" => RationalComodule.lieAction (B := A) V

include hA hred hconn in
theorem lie_stable_complement (S : Submodule ℂ V)
    (hS : ∀ (D : AlgebraicGroupLieAlgebra ℂ A) v, v ∈ S → ρ D v ∈ S) :
    ∃ T : Submodule ℂ V, IsCompl S T ∧
      ∀ (D : AlgebraicGroupLieAlgebra ℂ A) v, v ∈ T → ρ D v ∈ T := by
  haveI := pointRepresentation_semisimple hA hred c
  let W := lieStableSubcomoduleOfConnected hA hconn S hS
  let E := pointSubrepresentationOrderIso hA c
  obtain ⟨U,hU⟩ := exists_isCompl (E W)
  let T := E.symm U
  refine ⟨U.toSubmodule,?_,fun D v hv ↦ T.rid_lTensor_coact_mem (tangentFunctional A D) hv⟩
  exact ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hU.inf_eq_bot),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hU.sup_eq_top)⟩

end ClassicalFPP.ABPTV
