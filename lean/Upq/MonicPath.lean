import Upq.ConstantRadical
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! # Compactification of a monic quadratic on a half-line -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def path (H B C : Module.End ℂ V) (t : ℝ) : Module.End ℂ V :=
  (1-(t : ℂ))^2 • H + ((t : ℂ)*(1-t)) • (C-B-H) + (t : ℂ)^2 • B

omit [FiniteDimensional ℂ V] in
theorem path_zero (H B C : Module.End ℂ V) : path H B C 0 = H := by simp [path]
omit [FiniteDimensional ℂ V] in
theorem path_one (H B C : Module.End ℂ V) : path H B C 1 = B := by simp [path]

theorem path_continuous (H B C : Module.End ℂ V) :
    Continuous (fun p : ℝ × V ↦ path H B C p.1 p.2) := by
  simp only [path,LinearMap.add_apply,LinearMap.smul_apply]
  have ht := Complex.continuous_ofReal.comp (continuous_fst (Y := V))
  exact (((continuous_const.sub ht).pow 2).smul
    (H.continuous_of_finiteDimensional.comp continuous_snd)).add
    ((ht.mul (continuous_const.sub ht)).smul
      ((C-B-H).continuous_of_finiteDimensional.comp continuous_snd)) |>.add
        ((ht.pow 2).smul (B.continuous_of_finiteDimensional.comp continuous_snd))

omit [FiniteDimensional ℂ V] in
theorem path_eq {H B C R : Module.End ℂ V} {t : ℝ} (ht : 0 < t)
    (he : ∀ x, R x = (((1-t)/t : ℝ) : ℂ)^2 • H x +
      (((1-t)/t : ℝ) : ℂ) • (C x - B x - H x) + B x) :
    path H B C t = (t : ℂ)^2 • R := by
  have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  apply LinearMap.ext
  intro x
  simp only [path,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,he,
    smul_add,smul_smul]
  push_cast
  rw [show (t : ℂ)^2 * ((1-t)/t)^2 = (1-t)^2 by field_simp,
      show (t : ℂ)^2 * ((1-t)/t) = t*(1-t) by field_simp]

end Upq.Hermitian
