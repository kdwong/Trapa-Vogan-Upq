import Upq.OscillatorGlobalization

/-! # The derived action on a translated Hermitian coefficient -/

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

open scoped Matrix.Norms.L2Operator
open NormedSpace

local instance {p q : ℕ} : NormedAlgebra ℚ (UnitaryMatrixLie p q) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

theorem path_add {p q : ℕ} (G : UnitaryPair p q)
    {Z : G.g} (hZ : G.context.conjugation.lie Z = Z) (u v : ℝ) :
    path G hZ (u+v) = path G hZ u * path G hZ v := by
  apply Subtype.ext
  apply Units.ext
  change exp ((u+v) • G.coords.lie Z) = exp (u • G.coords.lie Z) * exp (v • G.coords.lie Z)
  rw [add_smul,exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)]

namespace Globalization
variable (U : Globalization D)

def evaluation (y : U.E) : U.E →L[ℂ] ℂ :=
  ⟨U.H y,U.joint.comp (continuous_const.prodMk continuous_id)⟩

theorem derivative (P : Polar D.p D.q) :
    Differentiates D (U.source P).matrix D.X.action := by
  intro Z hZ x y g t
  let k := g * path D.G hZ t
  let f := (U.evaluation (U.ι y)).comp (U.π k)
  have h := (U.action Z hZ x f).star
  have he (z) : star (f z) = U.H (U.π k z) (U.ι y) := U.hermitian.eq _ _
  have hx (u) : star (f (U.π (path D.G hZ (u-t)) (U.ι x))) = U.matrix (g * path D.G hZ u) x y := by
    rw [he,U.eval,← mul_apply_eq_comp,← map_mul]
    dsimp [k]
    rw [mul_assoc,← path_add,add_sub_cancel]
  rw [he] at h
  have ht := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h :
    HasDerivAt (fun u ↦ star (f (U.π (path D.G hZ u) (U.ι x)))) _ (t-t))
  simp only [hx] at ht
  exact ht

end Globalization
end Upq.Oscillator
end
