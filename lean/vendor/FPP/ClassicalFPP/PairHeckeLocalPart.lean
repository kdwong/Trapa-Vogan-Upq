import ClassicalFPP.BalancedTensorAdjunction
import ClassicalFPP.PairHeckeEquivariant

noncomputable section

open scoped DirectSum TensorProduct

namespace ClassicalFPP.PairHecke

universe u v

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (a : algebra D hD hfin P hP →ₙₐ[ℂ] Module.End ℂ V)

local notation "e" => fun t ↦ tensorQuotient D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)
local notation "hunit" => exists_left_localUnit D hD hfin P hP
local notation "aLocal" => BalancedTensor.localAction a e hunit

/-- The vectors fixed by sufficiently large compact local identities form
a module for the algebraic pair. -/
def recoverLocalPart : Representations.{v} P :=
  recoverGKModule (V := BalancedTensor.localVectors a e) D hD hfin P hP aLocal
    (BalancedTensor.localAction_localUnit a e hunit)

/-- The recovered pair action has the original Hecke action on the locally unital subspace. -/
theorem recoverLocalPart_action :
    action D hD hfin hP (recoverLocalPart D hD hfin hP a) = aLocal := by
  have ha := BalancedTensor.localAction_localUnit a e hunit
  have he := recoverGKModule_action (V := BalancedTensor.localVectors a e) D hD hfin hP aLocal ha
  exact he

end ClassicalFPP.PairHecke
