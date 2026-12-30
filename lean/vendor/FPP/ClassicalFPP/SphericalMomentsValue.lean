import SharedGK.Modules.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! Rational continuation from the nonnegative integers. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Polynomial

/-- The rational continuation of a sequence has value `z` at `x`.
A common denominator is required to be nonzero at the point of evaluation. -/
def HasValue (x : ℂ) (a : ℕ → ℂ) (z : ℂ) : Prop :=
  ∃ p q : ℂ[X], q.eval x ≠ 0 ∧ (∀ m, a m * q.eval (m : ℂ) = p.eval (m : ℂ)) ∧
    z * q.eval x = p.eval x

namespace HasValue
variable {x z w : ℂ} {a b : ℕ → ℂ}

theorem unique (h : HasValue x a z) (g : HasValue x a w) : z = w := by
  obtain ⟨p,q,hq,ha,hz⟩ := h
  obtain ⟨r,s,hs,hb,hw⟩ := g
  have e : p * s = r * q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    change (p*s).eval (n : ℂ) = (r*q).eval (n : ℂ)
    rw [eval_mul,eval_mul,← ha,← hb,mul_right_comm]
  have he := congrArg (Polynomial.eval x) e
  rw [eval_mul,eval_mul,← hz,← hw,mul_right_comm w] at he
  exact mul_right_cancel₀ (mul_ne_zero hq hs) (by simpa only [mul_assoc] using he)

theorem const (x c : ℂ) : HasValue x (fun _ ↦ c) c :=
  ⟨C c,1,by simp,by simp,by simp⟩

theorem parameter (x : ℂ) : HasValue x (fun m ↦ (m : ℂ)) x :=
  ⟨X,1,by simp,by simp,by simp⟩

theorem add (h : HasValue x a z) (g : HasValue x b w) :
    HasValue x (fun m ↦ a m + b m) (z+w) := by
  obtain ⟨p,q,hq,ha,hz⟩ := h
  obtain ⟨r,s,hs,hb,hw⟩ := g
  refine ⟨p*s+r*q,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,fun m ↦ ?_,?_⟩
  · rw [eval_mul,eval_add,eval_mul,eval_mul,← ha,← hb]
    ring
  · rw [eval_mul,eval_add,eval_mul,eval_mul,← hz,← hw]
    ring

theorem mul (h : HasValue x a z) (g : HasValue x b w) :
    HasValue x (fun m ↦ a m * b m) (z*w) := by
  obtain ⟨p,q,hq,ha,hz⟩ := h
  obtain ⟨r,s,hs,hb,hw⟩ := g
  refine ⟨p*r,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,fun m ↦ ?_,?_⟩
  · rw [eval_mul,eval_mul,← ha,← hb,mul_mul_mul_comm]
  · rw [eval_mul,eval_mul,← hz,← hw,mul_mul_mul_comm]

theorem sub (h : HasValue x a z) (g : HasValue x b w) :
    HasValue x (fun m ↦ a m - b m) (z-w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((const x (-1)).mul g)

theorem congr (h : HasValue x a z) (e : ∀ m, a m = b m) : HasValue x b z :=
  funext e ▸ h

end HasValue

end ClassicalFPP.SphericalMoments
