import Upq.OscillatorTensor

/-! # Absolute convergence on the full algebraic tensor product -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
variable {S : Source D P}

namespace Tensor
variable (E : Tensor S r s V)

theorem continuous_matrix (x y : V) : Continuous fun g ↦ E.matrix g x y := by
  induction x using E.induction with
  | hp u x =>
    induction y using E.induction with
    | hp v y =>
      simp only [E.product]
      exact (E.continuous u v).mul (S.continuous x y).star
    | hz => simp; exact continuous_const
    | ha _ _ hx hy => simp only [map_add]; exact hx.add hy
    | hs c _ hx => simp only [map_smul]; exact hx.const_smul c
  | hz => simp; exact continuous_const
  | ha _ _ hx hy => simp only [map_add,LinearMap.add_apply]; exact hx.add hy
  | hs c _ hx => simp only [map_smulₛₗ,LinearMap.smul_apply]; exact hx.const_smul (conj c)

variable (hb : E.Bounded) (hn : S.exponent + 2*((D.p:ℝ)+D.q-1) < (r:ℝ)+s)
include hb hn

theorem integrable_pure (u v : E.Y) (x y : D.X.V) :
    Integrable (fun g ↦ E.matrix g (E.pure u x) (E.pure v y)) P.haar := by
  obtain ⟨A,_,ha⟩ := S.growth x y
  obtain ⟨C,_,hc⟩ := E.decay hb u v
  refine P.integrable (E.continuous_matrix _ _) hn ⟨C*A,?_⟩
  intro k l t
  rw [E.product,norm_mul,Complex.norm_conj]
  refine (mul_le_mul (hc k l t) (ha k l t) (norm_nonneg _) ((norm_nonneg _).trans (hc k l t))).trans ?_
  unfold majorizing
  exact le_of_eq (by ring)

theorem integrable (x y : V) : Integrable (fun g ↦ E.matrix g x y) P.haar := by
  induction x using E.induction with
  | hp u x =>
    induction y using E.induction with
    | hp v y => exact E.integrable_pure hb hn u v x y
    | hz => simp
    | ha _ _ hx hy => simp only [map_add]; exact hx.add hy
    | hs c _ hx => simp only [map_smul]; exact hx.smul c
  | hz => simp
  | ha _ _ hx hy => simp only [map_add,LinearMap.add_apply]; exact hx.add hy
  | hs c _ hx => simp only [map_smulₛₗ,LinearMap.smul_apply]; exact hx.smul (conj c)

end Tensor
end Upq.Oscillator
end
