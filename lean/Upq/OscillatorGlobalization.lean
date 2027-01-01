import Upq.CoefficientSeminorm
import Upq.OscillatorProductRule

/-! # Moderate growth of the coefficients of a Hermitian globalization -/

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

/-- The part of a smooth globalization needed below. Its invariant
form is jointly continuous. We need the derivative at the identity
only after applying a continuous linear functional. -/
structure Globalization (D : Datum) where
  E : Type
  [add : AddCommGroup E]
  [module : Module ℂ E]
  [top : TopologicalSpace E]
  [group : IsTopologicalAddGroup E]
  [smul : ContinuousSMul ℂ E]
  [convex : PolynormableSpace ℂ E]
  π : RealGroup D.p D.q →* (E →L[ℂ] E)
  continuous : ∀ x, Continuous fun g ↦ π g x
  moderate : ∀ p : Seminorm ℂ E, Continuous p →
    ∃ (n : ℕ) (q : Seminorm ℂ E), Continuous q ∧
      ∀ g x, p (π g x) ≤ height g ^ n * q x
  ι : D.X.V →ₗ[ℂ] E
  injective : Function.Injective ι
  action : ∀ Z, ∀ hZ : D.G.context.conjugation.lie Z = Z, ∀ x (f : E →L[ℂ] ℂ),
    HasDerivAt (fun t ↦ f (π (path D.G hZ t) (ι x))) (f (ι (D.X.action Z x))) 0
  H : Sesqui E
  joint : Continuous fun z : E × E ↦ H z.1 z.2
  hermitian : H.IsSymm
  invariant : ∀ g x y, H (π g x) (π g y) = H x y
  restrict : ∀ x y, H (ι x) (ι y) = D.H.toForm x y

attribute [instance] Globalization.add Globalization.module Globalization.top Globalization.group
  Globalization.smul Globalization.convex

namespace Globalization
variable (U : Globalization D)

def matrix (g : RealGroup D.p D.q) : Sesqui D.X.V :=
  (U.H.comp ((U.π g).toLinearMap.comp U.ι)).compl₂ U.ι

theorem eval (g) (x y) : U.matrix g x y = U.H (U.π g (U.ι x)) (U.ι y) := rfl

theorem symmetry (g) (x y) : conj (U.matrix g x y) = U.matrix g⁻¹ y x := by
  rw [U.eval,U.eval,U.hermitian.eq,← U.invariant g⁻¹ _ (U.π g (U.ι x))]
  rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
  rfl

theorem growth : ∃ n : ℕ, ∀ x y, ∃ C : ℝ, 0 ≤ C ∧ ∀ g,
    ‖U.matrix g x y‖ ≤ C * height g ^ n := by
  obtain ⟨p,hp,h⟩ := uniform_seminorm U.H U.joint
  obtain ⟨n,q,_,hq⟩ := U.moderate p hp
  refine ⟨n,fun x y ↦ ?_⟩
  obtain ⟨C,hC,h⟩ := h (U.ι y)
  refine ⟨C * q (U.ι x),mul_nonneg hC (apply_nonneg _ _),fun g ↦ ?_⟩
  exact (h _).trans ((mul_le_mul_of_nonneg_left (hq g (U.ι x)) hC).trans_eq (by ring))

def source (P : Polar D.p D.q) : Source D P where
  matrix := U.matrix
  at_one := by
    ext x y : 2
    rw [U.eval,map_one]
    exact U.restrict x y
  continuous x y :=
    U.joint.comp ((U.continuous (U.ι x)).prodMk (continuous_const (y := U.ι y)))
  symmetry := U.symmetry
  order := U.growth.choose
  moderate := U.growth.choose_spec

end Globalization
end Upq.Oscillator
end
