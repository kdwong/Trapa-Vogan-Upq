import Upq.OscillatorCoefficients

/-! # Canonical elementary tensors and their infinitesimal actions -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}

namespace Joint
variable (W : Joint D r s)

local notation "e" => ConjugateSpace.of D.X.V
local notation "T" => ConjugateSpace D.X.V ⊗[ℂ] W.B.V

def pure : W.B.V →ₗ[ℂ] D.X.V →ₗ⋆[ℂ] T where
  toFun u := ((TensorProduct.mk ℂ _ _).flip u).comp (e).toLinearMap
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem pure_tmul (u : W.B.V) (x : D.X.V) :
    W.pure u x = e x ⊗ₜ[ℂ] u := rfl

theorem span_pure : ⊤ ≤ Submodule.span ℂ {v | ∃ u x, W.pure u x = v} := by
  intro v hv
  clear hv
  induction v using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul x u =>
    obtain ⟨x,rfl⟩ := (e).surjective x
    exact Submodule.subset_span ⟨u,x,rfl⟩

theorem pure_target (Z : W.G.g) (u : W.B.V) (x : D.X.V) :
    W.targetAction Z (W.pure u x) = W.pure (W.B.action Z u) x :=
  W.target_apply _ _ _

set_option maxHeartbeats 450000 in
theorem pure_source (Z : D.G.g) (u : W.B.V) (x : D.X.V) :
    W.diagAction Z (W.pure u x) = W.pure (W.ρ Z u) x +
      W.pure u (D.X.action (D.G.context.conjugation.lie Z) x) := by
  have he : sourceOnBar D Z (e x) = e (D.X.action (D.G.context.conjugation.lie Z) x) :=
    conjugateModule_action_apply D.G.context.conjugation D.G.algebraic.separates D.X Z x
  rw [pure_tmul,diagonal_apply,he,add_comm]
  rfl

end Joint
end Upq.Oscillator
end
