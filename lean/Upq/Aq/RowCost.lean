import Upq.Aq.ThetaWeights

/-! # The shifted norm of a compact row with constant entries on each block -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Vogan.Data
variable {p q n : ℕ} {D : Data p q}

theorem trace_eq (D : Data p q) (k) :
    D.trace k = D.shift D.r k + D.shift D.s k := by
  have h (P : Prop) [Decidable P] (a b : ℤ) :
      (if P then a+b else 0) = (if P then a else 0) + (if P then b else 0) := by
    split <;> simp
  simp only [trace,shift,h,sum_add_distrib]
  ring

theorem shift_mono (D : Data p q) (c : Fin D.length → ℕ) : Monotone (D.shift c) := by
  intro i j hij
  apply sub_le_sub
  · refine sum_le_sum fun k _ ↦ ?_
    split_ifs <;> omega
  refine sum_le_sum fun k _ ↦ ?_
  split_ifs <;> omega

namespace Row
variable {f : Fin n → Fin D.length} {c : Fin D.length → ℕ}

private theorem by_block (hc : ∀ k, (univ.filter fun i ↦ f i = k).card = c k)
    (P : Fin D.length → Prop) [DecidablePred P] :
    (∑ i, if P (f i) then (1:ℝ) else 0) = ∑ k, if P k then (c k : ℝ) else 0 := by
  rw [← sum_fiberwise univ f]
  refine sum_congr rfl fun k _ ↦ ?_
  calc
    _ = ∑ i ∈ univ with f i = k, if P k then (1:ℝ) else 0 :=
      sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
    _ = _ := by simp [hc]

def root (f : Fin n → Fin D.length) (i j : Fin n) : ℝ :=
  if i < j ∧ f i = f j then 1 else 0

/-- Twice the compact half-sum is the sum of its contributions
from the roots between distinct blocks and those within a block. -/
theorem decompose (hc : ∀ k, (univ.filter fun i ↦ f i = k).card = c k)
    (hf : Antitone f) (i : Fin n) :
    (n : ℝ) - 1 - 2*i.val = (D.shift c (f i) : ℝ) +
      ∑ j, (root f i j - root f j i) := by
  have ht : (n : ℝ) - 1 - 2*i.val =
      (∑ j, if i < j then (1:ℝ) else 0) - ∑ j, if j < i then (1:ℝ) else 0 := by
    rw [sum_boole,sum_boole,
      show (univ.filter fun j ↦ i < j) = Ioi i by ext; simp,
      show (univ.filter fun j ↦ j < i) = Iio i by ext; simp,Fin.card_Ioi,Fin.card_Iio]
    have := i.isLt
    rw [Nat.cast_sub (show i.val ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    ring
  rw [ht,shift]
  push_cast
  rw [← by_block hc (fun k ↦ k < f i),← by_block hc (fun k ↦ f i < k),
    ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij|rfl|hij
  · rcases (hf hij.le).eq_or_lt with h|h
    · simp [root,hij,hij.not_gt,h]
    simp [root,hij,hij.not_gt,h,h.ne,h.ne',h.not_gt]
  · simp [root]
  rcases (hf hij.le).eq_or_lt with h|h
  · simp [root,hij,hij.not_gt,h]
  simp [root,hij,hij.not_gt,h,h.ne,h.ne',h.not_gt]

/-- Within each block the pairing with twice the half-sum is a
sum of nonnegative differences, one for each positive root. -/
theorem nonnegative (x : Fin n → ℝ)
    (hx : ∀ i j, i < j → f i = f j → x j ≤ x i) :
    0 ≤ ∑ i, x i * ∑ j, (root f i j - root f j i) := by
  simp only [sum_sub_distrib,mul_sub,mul_sum]
  rw [sub_nonneg, sum_comm (f := fun i j ↦ x i * root f j i)]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  by_cases h : i < j ∧ f i = f j
  · simpa [root,h] using hx i j h.1 h.2
  simp [root,h]

private theorem nearest {a : ℤ} {x t y z : ℝ} (hx : ∃ k : ℤ, x = k)
    (ha : |(a : ℝ) + t - z| ≤ 1/2) :
    ((a : ℝ) + (t+y))^2 + 2*((x-a)*z) + 2*((x-a)*y) ≤ (x+(t+y))^2 := by
  obtain ⟨k,rfl⟩ := hx
  have hs : 0 ≤ ((k:ℝ)-a) * (k-a+2*((a:ℝ)+t-z)) := by
    rcases lt_trichotomy a k with h|rfl|h
    · have h₁ : (a:ℝ)+1 ≤ k := by exact_mod_cast (show a+1 ≤ k by omega)
      exact mul_nonneg (by linarith) (by linarith [(abs_le.mp ha).1])
    · simp
    have h₁ : (k:ℝ)+1 ≤ a := by exact_mod_cast (show k+1 ≤ a by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [(abs_le.mp ha).2])
  linarith

/-- A simultaneous lower bound for all dominant integral weights.
The two nearest integers are both allowed at a half-integer. -/
theorem bound (hc : ∀ k, (univ.filter fun i ↦ f i = k).card = c k)
    (hf : Antitone f) (a : Fin D.length → ℤ) (z : Fin D.length → ℝ)
    (ha : ∀ k, |(a k : ℝ) + D.shift c k - z k| ≤ 1/2)
    (x : Fin n → ℝ) (hx : Antitone x) (hi : ∀ i, ∃ k : ℤ, x i = k) :
    (∑ i, ((a (f i) : ℝ) + n - 1 - 2*i.val)^2) +
      2 * (∑ i, (x i - a (f i)) * z (f i)) ≤
    ∑ i, (x i + n - 1 - 2*i.val)^2 := by
  have h := nonnegative (f := f) (fun i ↦ x i - a (f i)) fun i j hij e ↦
    sub_le_sub (hx hij.le) (by rw [e])
  apply le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h))
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have he (u : ℝ) : u + n - 1 - 2*i.val =
      u + ((D.shift c (f i) : ℝ) + ∑ j, (root f i j - root f j i)) := by
    rw [← decompose hc hf]
    ring
  rw [he,he]
  exact nearest (hi i) (ha _)

end Row
end Upq.Aq.Vogan.Data
end
