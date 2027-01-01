import Upq.OscillatorPolynomial
import Upq.OscillatorProductRule
import Upq.GridForm

/-! # The algebraic tensor and its analytic coefficient -/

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
variable {W : Joint D r s}

namespace Polynomial
variable (L : Polynomial W a b)

def ω (g : RealGroup D.p D.q) : Sesqui W.B.V :=
  ((Grid.form a b g).comp L.basis.symm.toLinearMap).compl₂ L.basis.symm.toLinearMap

theorem eval (g : RealGroup D.p D.q) (f k) :
    L.ω g (L.basis f) (L.basis k) = Grid.form a b g f k := by
  change Grid.form a b g (L.basis.symm (L.basis f)) (L.basis.symm (L.basis k)) = _
  rw [L.basis.symm_apply_apply,L.basis.symm_apply_apply]

/-- The infinitesimal equations for the Bargmann kernel of the two commuting actions. -/
structure Infinitesimal : Prop where
  derivative : Differentiates D L.ω W.ρ
  invariant : ∀ g Z u v, L.ω g (W.B.action Z u) v =
    L.ω g u (-(W.B.action (W.G.context.conjugation.lie Z) v))

variable (h : (r:ℤ)-s = a-b) (M : L.Infinitesimal)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def pairing (S : Source D P) : Tensor S r s W.tensor.B.V where
  poly := L.poly
  ω := L.ω
  continuous := fun u v ↦ Grid.continuous_form h (L.basis.symm u) (L.basis.symm v)
  symmetry := fun g u v ↦ Grid.symmetry_form h g (L.basis.symm u) (L.basis.symm v)
  pure := W.pure
  span := W.span_pure
  matrix := fun g ↦ Coefficients.tensor (S.matrix g) (L.ω g)
  product := fun _ u x v y ↦ Coefficients.tensor_apply _ _ x y u v

variable (hd : Differentiates D S.matrix D.X.action)

set_option maxHeartbeats 600000 in
def stage : Stage S r s where
  J := W.tensor
  E := L.pairing h S
  differential := (L.pairing h S).product_derivative W.diagAction W.ρ hd M.derivative W.pure_source
  invariant g Z := (L.pairing h S).product_adjoint g (W.targetAction Z)
    (W.targetAction (W.G.context.conjugation.lie Z)) _ _ (W.pure_target Z)
    (W.pure_target (W.G.context.conjugation.lie Z)) (M.invariant g Z)
  transport i j _ := W.pure_target (W.G.coords.generatorUnit (finSumFinEquiv i) (finSumFinEquiv j))

def actions : (L.stage h M hd).Actions where
  σ := W.ρ
  rational := (D.G.differential_decomposition W.source).1
  joint := W.pure_source
  stable := L.stable

def coordinates : Stage.Coordinates (L.actions h M hd) a b where
  basis := L.basis
  grade f d := (L.graded f d).trans (Grid.mem_layer f d)
  source := L.source
  target := L.target

theorem bargmann : (L.coordinates h M hd).Bargmann := by
  intro g
  refine ⟨_,(lift_exists g).choose_spec,fun m n ↦ ?_⟩
  change L.ω g (L.basis (Grid.mon m)) (L.basis (Grid.mon n)) = _
  rw [L.eval,Grid.form_mon]
  rfl

end Polynomial
end Joint
end Upq.Oscillator
end
