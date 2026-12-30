import ClassicalFPP.RegularCompletionAction
noncomputable section
open scoped TensorProduct

namespace ClassicalFPP.PairHecke
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (X : Representations.{u} P)

attribute [local irreducible] regularCompletionEnvelopingAction

local notation "CX" => RegularCompletion D hD hfin hP X
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Env" => regularCompletionEnvelopingAction (P := P) D hD hfin hP X

private abbrev adjointCompletionEval : CX ⊗[ℂ] Module.Dual ℂ g ≃ₗ[ℂ] (g →ₗ[ℂ] CX) :=
  (TensorProduct.comm ℂ CX (Module.Dual ℂ g)).trans (dualTensorHomEquiv ℂ g CX)

private theorem adjointCompletionEval_tmul (F : CX) (φ : Module.Dual ℂ g) (x : g) :
    adjointCompletionEval D hD hfin hP X (F ⊗ₜ[ℂ] φ) x = φ x • F := by
  simp [adjointCompletionEval, dualTensorHom_apply]

private abbrev completedLieLinear : g →ₗ[ℂ] Module.End ℂ CX :=
  ({ toFun := Env
     map_add' := map_add (Env)
     map_smul' := map_smul (Env) } : U →ₗ[ℂ] Module.End ℂ CX).comp
    (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap

/-- Transpose of the ambient Lie action on full regular completion. -/
def regularCompletionAdjointTransposeFull : CX →ₗ[ℂ] CX ⊗[ℂ] Module.Dual ℂ g :=
  (adjointCompletionEval D hD hfin hP X).symm.toLinearMap.comp
    (completedLieLinear D hD hfin hP X).flip

theorem regularCompletionAdjointTransposeFull_eval (F : CX) (x : g) :
    adjointCompletionEval D hD hfin hP X
        (regularCompletionAdjointTransposeFull D hD hfin hP X F) x =
      (Env) (UniversalEnvelopingAlgebra.ι ℂ x) F := by
  change adjointCompletionEval D hD hfin hP X
    ((adjointCompletionEval D hD hfin hP X).symm
      ((completedLieLinear D hD hfin hP X).flip F)) x = _
  exact LinearMap.congr_fun
    ((adjointCompletionEval D hD hfin hP X).apply_symm_apply
      ((completedLieLinear D hD hfin hP X).flip F)) x

/-- A finite basis expresses the transposed action as a finite tensor sum. -/
theorem regularCompletionAdjointTransposeFull_eq_sum {J : Type*} [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℂ g) (F : CX) :
    regularCompletionAdjointTransposeFull D hD hfin hP X F =
      ∑ j, (Env) (UniversalEnvelopingAlgebra.ι ℂ (b j)) F ⊗ₜ[ℂ] b.coord j := by
  apply (adjointCompletionEval D hD hfin hP X).injective
  apply b.ext
  intro k
  exact (regularCompletionAdjointTransposeFull_eval D hD hfin hP X F (b k)).trans (by
    symm
    simp [Module.Basis.coord_apply, Finsupp.single_apply])

end ClassicalFPP.PairHecke
