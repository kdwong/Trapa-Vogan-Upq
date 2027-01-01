import Upq.OscillatorIntegral

/-! # Right derivatives and target adjoints on elementary tensors -/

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

/-- The derived action in a differentiable matrix coefficient. -/
def Differentiates (D : Datum) (M : RealGroup D.p D.q → Sesqui V)
    (ρ : D.G.g →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∀ Z, ∀ hZ : D.G.context.conjugation.lie Z = Z, ∀ x y g t,
    HasDerivAt (fun s ↦ M (g * path D.G hZ s) x y)
      (M (g * path D.G hZ t) (ρ Z x) y) t

namespace Tensor
variable (E : Tensor S r s V)

theorem product_derivative (ρ : D.G.g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ : D.G.g →ₗ⁅ℂ⁆ Module.End ℂ E.Y)
    (hd : Differentiates D S.matrix D.X.action)
    (hω : Differentiates D E.ω σ)
    (hρ : ∀ Z u x, ρ Z (E.pure u x) = E.pure (σ Z u) x +
      E.pure u (D.X.action (D.G.context.conjugation.lie Z) x)) :
    E.Derivative ρ := by
  intro Z hZ x y g t
  induction x using E.induction with
  | hp u x =>
    induction y using E.induction with
    | hp v y =>
      simp only [hρ,hZ,map_add,LinearMap.add_apply,E.product]
      exact (hω Z hZ u v g t).mul (hd Z hZ x y g t).star
    | hz => simp; exact hasDerivAt_const t _
    | ha _ _ hx hy => simp only [map_add]; exact hx.add hy
    | hs c _ hx => simp only [map_smul,smul_eq_mul]; exact hx.const_mul c
  | hz => simp; exact hasDerivAt_const t _
  | ha _ _ hx hy => simp only [map_add,LinearMap.add_apply]; exact hx.add hy
  | hs c _ hx =>
    simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
    exact hx.const_mul _

theorem product_adjoint (g : RealGroup D.p D.q)
    (U U' : Module.End ℂ V) (A B : Module.End ℂ E.Y)
    (hu : ∀ u x, U (E.pure u x) = E.pure (A u) x)
    (hu' : ∀ u x, U' (E.pure u x) = E.pure (B u) x)
    (h : ∀ u v, E.ω g (A u) v = E.ω g u (-(B v))) (x y : V) :
    E.matrix g (U x) y = E.matrix g x (-(U' y)) := by
  induction x using E.induction with
  | hp u x =>
    induction y using E.induction with
    | hp v y => rw [hu,hu',map_neg,E.product,E.product,h,map_neg,neg_mul]
    | hz => simp
    | ha _ _ hx hy => simp only [map_add,neg_add,hx,hy]
    | hs c _ hx => simp only [map_smul,hx,← smul_neg]
  | hz => simp
  | ha _ _ hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | hs _ _ hx => simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,hx]

end Tensor
end Upq.Oscillator
end
