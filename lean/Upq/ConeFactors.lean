import Upq.ExchangeScalar

/-! # The two recurrences for a change of sign, equation (27)

The harmonic bidegrees (k,l) with k l ≠ 0 are absent in dimension one.
The recurrence is homogeneous in the scalar of the intertwining operator. -/

noncomputable section
open Finset
namespace Upq.Angular

def allowed (d k l : ℕ) := 0 < d ∨ k = 0 ∨ l = 0

def coneScalar (a t : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, ((a+j-t)/(a+j+t))

theorem cone_step {a t : ℝ} {u : ℕ → ℂ} (ha : 0 < a) (ht : 0 ≤ t) (k : ℕ)
    (h : ∀ j < k, ((a+j+t : ℝ) : ℂ) * u (j+1) = ((a+j-t : ℝ) : ℂ) * u j) :
    u k = (coneScalar a t k : ℂ) * u 0 := by
  induction k with
  | zero => simp [coneScalar]
  | succ k ih =>
    have hp : 0 < a + k + t := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hn : ((a+k+t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have he := h k (Nat.lt_succ_self _)
    rw [ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))] at he
    apply mul_left_cancel₀ hn
    rw [he,coneScalar,coneScalar,prod_range_succ,Complex.ofReal_mul,Complex.ofReal_div]
    field_simp

def minusHalf (d : ℕ) (b : ℤ) : ℝ := ((d : ℝ)+1-b)/2
def plusHalf (d : ℕ) (b : ℤ) : ℝ := ((d : ℝ)+1+b)/2

structure ConeRelations (d : ℕ) (b : ℤ) (t : ℝ) (u : ℕ → ℕ → ℂ) : Prop where
  nonzero : ∃ k l, allowed d k l ∧ u k l ≠ 0
  raiseK : ∀ k l, allowed d (k+1) l →
    ((minusHalf d b+k+t : ℝ) : ℂ) * u (k+1) l =
      ((minusHalf d b+k-t : ℝ) : ℂ) * u k l
  raiseL : ∀ k l, allowed d k (l+1) →
    ((plusHalf d b+l+t : ℝ) : ℂ) * u k (l+1) =
      ((plusHalf d b+l-t : ℝ) : ℂ) * u k l

namespace ConeRelations
variable {d : ℕ} {b : ℤ} {t : ℝ} {u : ℕ → ℕ → ℂ}

theorem formula (h : ConeRelations d b t u) (hb : |b| ≤ (d : ℤ)) (ht : 0 ≤ t)
    {k l} (ha : allowed d k l) :
    u k l = (coneScalar (minusHalf d b) t k : ℂ) *
      ((coneScalar (plusHalf d b) t l : ℂ) * u 0 0) := by
  have hh : |(b : ℝ)| ≤ (d : ℝ) := by exact_mod_cast hb
  rw [abs_le] at hh
  have hm : 0 < minusHalf d b := by unfold minusHalf; linarith
  have hp : 0 < plusHalf d b := by unfold plusHalf; linarith
  rw [← cone_step (u := u 0) hp ht l (fun j _ ↦ h.raiseL 0 j (.inr (.inl rfl)))]
  exact cone_step (u := fun i ↦ u i l) hm ht k (fun j hj ↦ h.raiseK j l (by
    unfold allowed at *
    omega))

theorem initial (h : ConeRelations d b t u) (hb : |b| ≤ (d : ℤ)) (ht : 0 ≤ t) :
    u 0 0 ≠ 0 := by
  obtain ⟨k,l,ha,hne⟩ := h.nonzero
  intro he
  exact hne (by rw [h.formula hb ht ha,he,mul_zero,mul_zero])

end ConeRelations
end Upq.Angular
