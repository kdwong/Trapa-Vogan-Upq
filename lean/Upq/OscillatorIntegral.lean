import Upq.OscillatorConvergence
import Upq.RightDerivatives
import Upq.CartanPath
import Upq.ConnectedForm

/-! # Integration on polynomial tensors and infinitesimal coinvariants -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
variable {S : Source D P}

namespace Tensor
variable (E : Tensor S r s V) (hb : E.Bounded)

/-- The sesquilinear pairing before taking coinvariants. -/
def integral (hn : S.exponent + 2*((D.p:ℝ)+D.q-1) < (r:ℝ)+s) : Sesqui V where
  toFun x :=
    { toFun := fun y ↦ ∫ g, E.matrix g x y ∂P.haar
      map_add' := fun y z ↦ by
        simp only [map_add,integral_add (E.integrable hb hn x y) (E.integrable hb hn x z)]
      map_smul' := fun c y ↦ by simp only [map_smul,integral_smul,RingHom.id_apply] }
  map_add' x z := by
    ext y : 1
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_add,LinearMap.add_apply,
      integral_add (E.integrable hb hn x y) (E.integrable hb hn z y)]
  map_smul' c x := by
    ext y : 1
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_smulₛₗ,LinearMap.smul_apply,integral_smul]

variable (hn : S.exponent + 2*((D.p:ℝ)+D.q-1) < (r:ℝ)+s)

theorem integral_apply (v w) : E.integral hb hn v w = ∫ g, E.matrix g v w ∂P.haar := rfl

theorem hermitian : (E.integral hb hn).IsSymm := by
  constructor
  intro v w
  change conj (E.integral hb hn v w) = E.integral hb hn w v
  rw [integral_apply,integral_apply,← integral_conj]
  simp only [E.conjugate]
  exact integral_inv_eq_self (fun g ↦ E.matrix g w v) _

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Differentiation of right translations along the real Lie algebra. -/
def Derivative (ρ : D.G.g →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∀ Z, ∀ hZ : D.G.context.conjugation.lie Z = Z, ∀ x y g t,
    HasDerivAt (fun s ↦ E.matrix (g * path D.G hZ s) x y)
      (E.matrix (g * path D.G hZ t) (ρ Z x) y) t

theorem annihilates {ρ : D.G.g →ₗ⁅ℂ⁆ Module.End ℂ V} (hd : E.Derivative ρ)
    (Z : D.G.g) (x y : V) : E.integral hb hn (ρ Z x) y = 0 := by
  let τ := D.G.context.conjugation
  have he (X) (hX : τ.lie X = X) : E.integral hb hn (ρ X x) y = 0 := by
    let _ : SFinite P.haar := by rw [← P.formula.map_eq]; infer_instance
    exact integral_derivative (E.integrable hb hn x y) (E.integrable hb hn _ _) (E.continuous_matrix _ _)
      (continuous_path D.G hX) (hd X hX x y)
  have hr := he (Z + τ.lie Z) (by rw [map_add,τ.involutive,add_comm])
  have hi := he (Complex.I • (Z - τ.lie Z)) (by
    rw [map_smulₛₗ,map_sub,τ.involutive,Complex.conj_I,neg_smul,← smul_neg,neg_sub])
  simp only [map_add,LinearMap.add_apply] at hr
  simp only [map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,map_smulₛₗ,
    Complex.conj_I,smul_eq_zero,neg_eq_zero,Complex.I_ne_zero,false_or] at hi
  linear_combination (hr + hi)/2

end Tensor
end Upq.Oscillator
end
