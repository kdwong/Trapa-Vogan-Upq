import Upq.CartanLogDerivative

/-! # Differentiation of the normalized vacuum coefficient -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

def LogDeriv (f : ℝ → ℂ) (u : ℂ) (t : ℝ) : Prop := HasDerivAt f (f t * u) t

namespace LogDeriv
variable {f k : ℝ → ℂ} {u v : ℂ} {t : ℝ}

theorem mul (h : LogDeriv f u t) (e : LogDeriv k v t) :
    LogDeriv (fun z ↦ f z * k z) (u+v) t := by
  unfold LogDeriv at *
  convert h.mul e using 1 <;> first | rfl | ring

theorem conjugate (h : LogDeriv f u t) :
    LogDeriv (fun z ↦ conj (f z)) (conj u) t := by
  unfold LogDeriv at *
  simpa only [star_mul',starRingEnd_apply] using h.star

theorem inv (h : LogDeriv f u t) (hn : f t ≠ 0) :
    LogDeriv (fun z ↦ (f z)⁻¹) (-u) t := by
  unfold LogDeriv at *
  convert h.inv hn using 1 <;> first | rfl | field_simp

theorem pow (h : LogDeriv f u t) (n : ℕ) : LogDeriv (fun z ↦ f z ^ n) (n * u) t := by
  induction n with
  | zero => simpa [LogDeriv] using (hasDerivAt_const t (1:ℂ))
  | succ n ih =>
    convert ih.mul h using 1
    · simp [pow_succ]
    · push_cast
      ring

theorem zpow (h : LogDeriv f u t) (hn : f t ≠ 0) (n : ℤ) :
    LogDeriv (fun z ↦ f z ^ n) (n * u) t := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    convert (h.inv hn).pow (n+1) using 1
    · simp [zpow_negSucc,inv_pow]
    · simp; ring

end LogDeriv

def drift (a : ℤ) (r s : ℕ) (g : RealGroup p q) (X : LieMatrix p q) :=
  -(a:ℂ) * X.trace - r * conj (traceLower g X) - s * traceLower g X

theorem Tangent.correction {γ : ℝ → RealGroup p q} {X : LieMatrix p q} {t : ℝ}
    (h : Tangent γ X t) {a b : ℤ} {r s : ℕ} (hd : (r:ℤ)-s = a-b) :
    HasDerivAt (fun z ↦ Cartan.correction (γ z) a b r)
      (Cartan.correction (γ t) a b r * drift a r s (γ t) X) t := by
  have h₁ : LogDeriv (fun z ↦ (matrix (γ z)).det) X.trace t := h.det
  have h₂ : LogDeriv (fun z ↦ lowerDet (γ z)) (traceLower (γ t) X) t := h.lower
  have hd' := (lower_unit (γ t)).ne_zero
  have hf := ((h₁.zpow (norm_ne_zero_iff.mp (by rw [det_norm]; norm_num)) (-a)).mul
    ((h₂.conjugate.inv ((map_ne_zero _).mpr hd')).pow r)).mul ((h₂.inv hd').pow s)
  simp_rw [correction_integral _ hd]
  simpa only [LogDeriv,drift,Int.cast_neg,mul_neg,sub_eq_add_neg] using hf

end Upq.Cartan
end
