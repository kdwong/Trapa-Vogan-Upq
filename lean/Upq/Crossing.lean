import Upq.JointChoice
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # An increasing Hermitian pencil and a commuting family -/

noncomputable section
open LinearMap Module.End Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

structure Crossing (A B : ℝ → Module.End ℂ V) (M : Module.End ℂ V) : Prop where
  left : ∀ t, (A t).IsSymmetric
  right : ∀ t, (B t).IsSymmetric
  comm : ∀ t, Commute (A t) (B t)
  slope : ∀ s t v, A s v = A t v + ((s-t:ℝ) : ℂ) • M v
  strict : ∀ v, ‖v‖ = 1 → 0 < square M v
  cont : Continuous fun p : ℝ × V ↦ B p.1 p.2
  kernel : ∀ t ∈ Ioo (0:ℝ) 1, ker (B t) ≤ ker (A t)
  start : ∀ x, UnitLine (A 0) (B 0) x → square (A 0) x < 0 → 0 < square (B 0) x

variable {A B : ℝ → Module.End ℂ V} {M : Module.End ℂ V} {s t : ℝ} {x v : V}
namespace Crossing
variable (h : Crossing A B M)
include h

theorem continuous_left : Continuous fun p : ℝ × V ↦ A p.1 p.2 := by
  rw [show (fun p : ℝ × V ↦ A p.1 p.2) =
    (fun p : ℝ × V ↦ A 0 p.2 + ((p.1-0:ℝ) : ℂ) • M p.2) by funext p; exact h.slope _ _ _]
  exact ((A 0).continuous_of_finiteDimensional.comp continuous_snd).add
    ((Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).smul
      (M.continuous_of_finiteDimensional.comp continuous_snd))

omit [FiniteDimensional ℂ V] in
theorem relation (hv : UnitLine (A t) (B t) v) (hx : UnitLine (A s) (B s) x) :
    ((square (A s) x - square (A t) v : ℝ) : ℂ) * ⟪v,x⟫_ℂ =
      ((s-t : ℝ) : ℂ) * ⟪M v,x⟫_ℂ := by
  have e := h.left s v x
  rw [h.slope s t,hv.2.1,hx.2.1,inner_add_left,inner_smul_left,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.conj_ofReal] at e
  rw [Complex.ofReal_sub,sub_mul,← e,add_sub_cancel_left]

omit [FiniteDimensional ℂ V] in
theorem slope_identity (hv : UnitLine (A t) (B t) v) (hx : UnitLine (A s) (B s) x) :
    (square (A s) x - square (A t) v)*‖⟪v,x⟫_ℂ‖^2 = (s-t)*crossingPair (M v) v x := by
  have e := congrArg (fun a : ℂ ↦ (a * ⟪x,v⟫_ℂ).re) (h.relation hv hx)
  rw [mul_assoc,mul_assoc,← inner_conj_symm x v,Complex.mul_conj,
    Complex.re_ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul] at e
  simpa only [crossingPair,inner_conj_symm] using e

end Crossing
end Upq.Hermitian
