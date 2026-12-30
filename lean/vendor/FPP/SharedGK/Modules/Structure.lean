import SharedGK.Modules.Basic
import SharedGK.Modules.GroupCoactions
import ClassicalFPP.EnvelopingActionCoaction

/-! The abelian category and the adjoint representation. -/

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.GKCoordinates.Presentation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} (R : Presentation P)

include R in
theorem injective : Function.Injective P.inclusion := by
  intro x y h
  obtain ⟨X, rfl⟩ := R.onto x
  obtain ⟨Y, rfl⟩ := R.onto y
  rw [R.embedding, R.embedding] at h
  exact congrArg R.tangent (R.pair.injective h)

theorem adjoint_action : R.action P.adjoint = R.pair.adjoint := by
  apply MonoidHom.ext
  intro k
  apply LinearMap.ext
  intro v
  rw [R.action_apply]
  exact LinearMap.congr_fun (R.adjoint k) v

include R in
theorem adjoint_equations : P.Equations P.adjoint (LieAlgebra.ad ℂ g) := by
  apply (R.isGKModule_iff _ _).mp
  rw [R.adjoint_action]
  exact ⟨R.pair.rational, R.pair.map_lie, R.pair.differential⟩

include R in
theorem preservesBracket : EnvelopingCoaction.PreservesBracket P.adjoint := by
  intro x y
  let _ := P.adjoint
  let _ := TauCeti.Comodule.tensor ℂ A g g
  obtain ⟨F, hF⟩ := R.adjoint_equations.2
  have h := F.map_coact_apply (x ⊗ₜ[ℂ] y)
  change F.toLinearMap.rTensor A ((TauCeti.Comodule.tensor ℂ A g g).coact
    (x ⊗ₜ[ℂ] y)) = P.adjoint.coact (F.toLinearMap (x ⊗ₜ[ℂ] y)) at h
  rw [hF, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul] at h
  exact h.symm

include R in
theorem adjoint_differential :
    letI := P.adjoint
    ∀ (Y : AlgebraicGroupLieAlgebra ℂ A) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional A Y) x = ⁅P.inclusion Y, x⁆ :=
  fun Y x ↦ LinearMap.congr_fun (R.adjoint_equations.1 Y).symm x

end ClassicalFPP.GKCoordinates.Presentation
