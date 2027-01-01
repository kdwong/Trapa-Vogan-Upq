import Upq.OscillatorQuotient
import ClassicalFPP.PairTrivialCoefficients
import ClassicalFPP.PairHermitianDualFunctor

/-! # The diagonal action on the tensor with the conjugate module -/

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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev bar (D : Datum) : Representations.{0} D.G.pair :=
  conjugateModule D.X D.G.context.conjugation D.G.algebraic.separates

abbrev diagonal : Representations.{0} D.G.pair :=
  tensorProduct (bar D) W.source D.G.algebraic.separates

abbrev target : Representations.{0} W.G.pair :=
  tensorProduct (trivialCoefficients W.G.pair (ModuleCat.of ℂ (ConjugateSpace D.X.V))) W.B
    W.G.algebraic.separates

abbrev diagAction : D.G.g →ₗ⁅ℂ⁆ Module.End ℂ (ConjugateSpace D.X.V ⊗[ℂ] W.B.V) :=
  W.diagonal.action

abbrev targetAction : W.G.g →ₗ⁅ℂ⁆ Module.End ℂ (ConjugateSpace D.X.V ⊗[ℂ] W.B.V) :=
  W.target.action

theorem target_apply (Z : W.G.g) (x : ConjugateSpace D.X.V) (u : W.B.V) :
    W.targetAction Z (x ⊗ₜ[ℂ] u) = x ⊗ₜ[ℂ] W.B.action Z u :=
  ((morphism_intertwines
    (trivialCoefficientTensorInsertion W.G.pair W.G.algebraic.separates W.B
      (ModuleCat.of ℂ (ConjugateSpace D.X.V)) x)).1 Z u).symm

abbrev sourceOnBar (D : Datum) (Z : D.G.g) : Module.End ℂ (ConjugateSpace D.X.V) :=
  (bar D).action Z

theorem diagonal_apply (Z : D.G.g) (x : ConjugateSpace D.X.V) (u : W.B.V) :
    W.diagAction Z (x ⊗ₜ[ℂ] u) =
      sourceOnBar D Z x ⊗ₜ[ℂ] u + x ⊗ₜ[ℂ] W.ρ Z u :=
  tensorProduct_action_tmul (bar D) W.source D.G.algebraic.separates Z x u

set_option maxHeartbeats 700000 in
def tensor : Joint D r s where
  G := W.G
  B := W.target
  ρ := W.diagAction
  sourceCompact := W.diagonal.coaction
  compatible := W.diagonal.compatible
  commute := by
    intro Z U v
    change ConjugateSpace D.X.V ⊗[ℂ] W.B.V at v
    change W.targetAction U (W.diagAction Z v) = W.diagAction Z (W.targetAction U v)
    induction v using TensorProduct.induction_on with
    | zero => rw [(W.diagAction Z).map_zero,(W.targetAction U).map_zero,(W.diagAction Z).map_zero]
    | add x y hx hy => rw [(W.diagAction Z).map_add, (W.targetAction U).map_add, hx, hy,
        (W.targetAction U).map_add, (W.diagAction Z).map_add]
    | tmul x u =>
      rw [diagonal_apply,map_add,target_apply,target_apply,target_apply,diagonal_apply,W.commute]

end Joint
end Upq.Oscillator
end
