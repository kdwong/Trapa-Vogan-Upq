import Upq.Phi
import Upq.Degree

/-! # The exact identity (17) for the shifted norms -/

noncomputable section
open ClassicalFPP Finset
namespace Upq
variable {p q r s : ℕ}

def squareChange (c x : ℝ) : ℝ := (c + x)^2 - c^2

theorem split_square (c A B x : ℝ) :
    squareChange (c+A) (max x 0) + squareChange (c+B) (min x 0) =
      squareChange c x + (A+B)*x + (A-B)*|x| := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h]
    unfold squareChange
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h]
    unfold squareChange
    ring

theorem rowNorm_change (x : Fin p → ℝ) (a : ℝ) :
    rowNorm x - rowNorm (fun _ : Fin p ↦ a) =
      ∑ i, squareChange (a + p - 1 - 2 * i.val) (x i - a) := by
  unfold rowNorm
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by unfold squareChange; ring

theorem rowNorm_ends (hr : p+q ≤ r) (u : Fin p → ℝ) (v : Fin q → ℝ) (c : ℝ) :
    rowNorm (fun i ↦ attachEnds r u v i + c) - rowNorm (fun _ : Fin r ↦ c) =
      (∑ i, squareChange (c + r - 1 - 2 * i.val) (u i)) +
      ∑ j, squareChange (c + 2*q - r - 1 - 2 * j.val) (v j) := by
  rw [rowNorm_change]
  simp only [add_sub_cancel_right]
  rw [sum_attachEnds hr u v (fun i z ↦ squareChange (c + r - 1 - 2 * i.val) z)
    (fun i ↦ by simp [squareChange])]
  congr 1
  · apply sum_congr rfl
    intro j _
    simp only [rightPlace_val, Nat.cast_add, Nat.cast_sub (by omega : q ≤ r)]
    congr 1
    ring

theorem phi_changes (hr : p + q ≤ r) (hs : p + q ≤ s)
    (a b : ℤ) (μ : UnitaryWeight p q) :
    (phi r s a b μ).cost - (vacuum r s 0 (q-p)).cost =
      ((∑ i, squareChange ((r : ℝ) - 1 - 2 * (i.val : ℝ)) (max (μ.top i - a) 0)) +
       (∑ j, squareChange (2*(q : ℝ) - r - 1 - 2 * j.val) (min (μ.bottom j - b) 0))) +
      ((∑ j, squareChange ((q : ℝ)-p+s-1-2*j.val) (max (μ.bottom j - b) 0)) +
       (∑ i, squareChange ((q : ℝ)-p+2*p-s-1-2*i.val) (min (μ.top i - a) 0))) := by
  rw [cost_eq, cost_eq, add_sub_add_comm]
  have hp := rowNorm_ends hr (fun i ↦ max (μ.top i - a) 0)
    (fun j ↦ min (μ.bottom j - b) 0) 0
  have hq := rowNorm_ends (show q+p ≤ s by omega) (fun j ↦ max (μ.bottom j - b) 0)
    (fun i ↦ min (μ.top i - a) 0) ((q : ℝ) - p)
  simp only [zero_add, add_zero] at hp
  simp only [phi, splice, vacuum, Int.cast_zero, Int.cast_sub, Int.cast_natCast]
  have ht (x : ℝ) : x - ((p : ℝ) - q) = x + ((q : ℝ) - p) := by ring
  simp only [ht]
  exact congrArg₂ (· + ·) hp hq

theorem norm_difference_vacuum (hr : p + q ≤ r) (hs : p + q ≤ s)
    {a b : ℤ} (hab : (r : ℤ) - s = a - b) (μ : UnitaryWeight p q) :
    (phi r s a b μ).cost - (vacuum r s 0 (q-p)).cost =
      μ.cost - (vacuum p q a b).cost +
      ((r : ℝ)-p-a+(q-s-a)) * (total μ - total (vacuum p q a b)) +
      ((r : ℝ)+s-p-q) * degree a b μ := by
  have hrank : (r : ℝ) - s = (a : ℝ) - b := by exact_mod_cast hab
  let A : ℝ := (r : ℝ)-p-a
  let B : ℝ := (q : ℝ)-s-a
  have hAB : (r : ℝ)+s-p-q = A-B := by dsimp only [A,B]; ring
  rw [phi_changes hr hs, cost_eq, cost_eq, add_sub_add_comm (μ.top |> rowNorm),
    degree_eq, hAB]
  simp only [total, Fintype.sum_sum_type, entry_top, entry_bottom, vacuum]
  rw [add_sub_add_comm (∑ i, μ.top i), mul_add, mul_add, rowNorm_change, rowNorm_change]
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, mul_sum, mul_sum]
  rw [add_add_add_comm _ (∑ j, squareChange (2*(q : ℝ) - r - 1 - 2 * j.val)
    (min (μ.bottom j - b) 0))]
  have h₁ (i : Fin p) :
      squareChange ((r : ℝ) - 1 - 2 * (i.val : ℝ)) (max (μ.top i - a) 0) +
      squareChange ((q : ℝ)-p+2*p-s-1-2*i.val) (min (μ.top i - a) 0) =
      squareChange ((a : ℝ)+p-1-2*i.val) (μ.top i - a) +
        (A+B)*(μ.top i - a) + (A-B)*|μ.top i - a| := by
    rw [← split_square]
    dsimp only [A,B]
    congr 2 <;> ring
  have h₂ (j : Fin q) :
      squareChange ((q : ℝ)-p+s-1-2*j.val) (max (μ.bottom j - b) 0) +
      squareChange (2*(q : ℝ) - r - 1 - 2 * j.val) (min (μ.bottom j - b) 0) =
      squareChange ((b : ℝ)+q-1-2*j.val) (μ.bottom j - b) +
        (A+B)*(μ.bottom j - b) + (A-B)*|μ.bottom j - b| := by
    rw [← split_square]
    dsimp only [A,B]
    congr 2 <;> linarith
  have hu := sum_congr (s₁ := univ) rfl (fun i _ ↦ h₁ i)
  have hl := sum_congr (s₁ := univ) rfl (fun j _ ↦ h₂ j)
  simp only [sum_add_distrib] at hu hl
  change _ = _ + ((∑ i, (A+B) * (μ.top i - a)) + (∑ j, (A+B) * (μ.bottom j - b))) + _
  linarith only [hu,hl]

/-- Equation (17). -/
theorem norm_phi (hr : p+q ≤ r) (hs : p+q ≤ s)
    {a b : ℤ} (hab : (r : ℤ) - s = a - b) {μ τ : UnitaryWeight p q} (ht : total μ = total τ) :
    (phi r s a b μ).cost - (phi r s a b τ).cost =
      μ.cost - τ.cost + ((r : ℝ)+s-p-q) * (degree a b μ - degree a b τ) := by
  have h₁ := norm_difference_vacuum hr hs hab μ
  have h₂ := norm_difference_vacuum hr hs hab τ
  rw [ht] at h₁
  linarith only [h₁,h₂]

end Upq
