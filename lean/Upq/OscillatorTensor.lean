import Upq.PolarIntegral
import Upq.CartanGrowth
import Upq.Gram
import Upq.FockDegrees
import Upq.Datum

/-! # Coefficients of the oscillator tensored with the contragredient -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}

/-- Matrix coefficients of the fixed Hermitian source. Moderate growth
gives one exponent for all pairs of algebraic vectors. -/
structure Source (D : Datum) (P : Polar D.p D.q) where
  matrix : RealGroup D.p D.q → Sesqui D.X.V
  at_one : matrix 1 = D.H.toForm
  continuous : ∀ x y, Continuous fun g ↦ matrix g x y
  symmetry : ∀ g x y, conj (matrix g x y) = matrix g⁻¹ y x
  order : ℕ
  moderate : ∀ x y, ∃ C : ℝ, 0 ≤ C ∧ ∀ g,
    ‖matrix g x y‖ ≤ C * height g ^ order

namespace Source
variable (S : Source D P)

def exponent := (S.order : ℝ) * 2

theorem growth (x y : D.X.V) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k l : Rotation D.p D.q, ∀ t,
    ‖S.matrix (k.val * P.a t * l.val) x y‖ ≤ C * Real.exp (S.exponent * radius t) := by
  obtain ⟨C,hc,h⟩ := S.moderate x y
  refine ⟨C * heightConstant D.p D.q ^ S.order,by unfold heightConstant; positivity,?_⟩
  intro k l t
  refine (h _).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by unfold height; positivity) (height_bound P k l t) S.order) hc).trans_eq ?_)
  rw [mul_pow,← Real.exp_nat_mul,exponent,mul_assoc (S.order:ℝ),mul_assoc]

end Source

variable {S : Source D P}

/-- The source factor in an elementary tensor is conjugate-linear via
the invariant Hermitian form. The character twists are included in ω. -/
structure Tensor (S : Source D P) (r s : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  poly : PolynomialSpace r s 0 ((D.q:ℤ)-D.p)
  ω : RealGroup D.p D.q → Sesqui poly.V
  continuous : ∀ x y, Continuous fun g ↦ ω g x y
  symmetry : ∀ g x y, conj (ω g x y) = ω g⁻¹ y x
  pure : poly.V →ₗ[ℂ] D.X.V →ₗ⋆[ℂ] V
  span : ⊤ ≤ Submodule.span ℂ {v | ∃ u x, pure u x = v}
  matrix : RealGroup D.p D.q → Sesqui V
  product : ∀ g u x v y, matrix g (pure u x) (pure v y) = ω g u v * conj (S.matrix g x y)

namespace Tensor
variable (E : Tensor S r s V)

abbrev Y := E.poly.V

def Bounded : Prop := ∀ x y, ∃ C : ℝ, 0 ≤ C ∧ ∀ g,
  ‖E.ω g x y‖ ≤ C * vacuumNorm g ^ (r+s)

/-- The normalized polynomial coefficient bound and the determinant
of the complex-linear block give one factor of sech per column. -/
theorem decay (hb : E.Bounded) (u v : E.Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k l : Rotation D.p D.q, ∀ t,
    ‖E.ω (k.val * P.a t * l.val) u v‖ ≤ C * amplitude t ^ (r+s) := by
  obtain ⟨C,hc,h⟩ := hb u v
  exact ⟨C,hc,fun k l t ↦ by rw [← vacuum_angular P k l t]; exact h _⟩

theorem identity (u v : E.Y) (x y : D.X.V) :
    E.matrix 1 (E.pure u x) (E.pure v y) = E.ω 1 u v * D.H.toForm y x := by
  rw [E.product,S.at_one]
  exact congrArg (E.ω 1 u v * ·) (D.H.hermitian.eq _ _)

theorem induction {p : V → Prop} (hp : ∀ u x, p (E.pure u x)) (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x+y)) (hs : ∀ c : ℂ, ∀ x, p x → p (c • x)) (v : V) : p v := by
  have hv := E.span (show v ∈ (⊤ : Submodule ℂ V) from trivial)
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨u,x,rfl⟩ := hv; exact hp _ _
  | zero => exact hz
  | add x y _ _ hx hy => exact ha _ _ hx hy
  | smul c x _ hx => exact hs _ _ hx

theorem conjugate (g : RealGroup D.p D.q) (x y : V) :
    conj (E.matrix g x y) = E.matrix g⁻¹ y x := by
  induction x using E.induction with
  | hp u x =>
    induction y using E.induction with
    | hp v y =>
      rw [E.product,E.product,map_mul,E.symmetry,S.symmetry]
    | hz => simp
    | ha _ _ hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
    | hs _ _ hx => simp [hx]
  | hz => simp
  | ha _ _ hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | hs _ _ hx => simp [hx]

end Tensor
end Upq.Oscillator
end
