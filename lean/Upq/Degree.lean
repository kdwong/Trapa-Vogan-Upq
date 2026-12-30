import Upq.Central
import Upq.Cuts

/-! # Section 3. The degree inequality for oscillator coinvariants -/

noncomputable section
open ClassicalFPP Finset
namespace Upq

variable {p q : ℕ}

/-- The two determinant powers of the oscillator action on the vacuum. -/
def vacuum (p q : ℕ) (a b : ℤ) : UnitaryWeight p q :=
  ⟨fun _ ↦ (a : ℝ), fun _ ↦ (b : ℝ)⟩

/-- Condition (7), allowing equality at the two dividing values. -/
def Separates (τ : UnitaryWeight p q) (S : Finset (Index p q)) (a b : ℤ) : Prop :=
  (∀ i ∈ S, entry (vacuum p q a b) i ≤ entry τ i) ∧
  (∀ i ∉ S, entry τ i ≤ entry (vacuum p q a b) i)

def degree (a b : ℤ) (μ : UnitaryWeight p q) : ℝ :=
  ∑ i, |entry μ i - entry (vacuum p q a b) i|

theorem degree_eq (a b : ℤ) (μ : UnitaryWeight p q) :
    degree a b μ = (∑ i, |μ.top i - a|) + ∑ j, |μ.bottom j - b| :=
  Fintype.sum_sum_type _

theorem degree_change {τ : UnitaryWeight p q} {S : Finset (Index p q)}
    {a b : ℤ} (h : Separates τ S a b) (μ : UnitaryWeight p q) :
    2 * (sumOn μ S - sumOn τ S) - (total μ - total τ) ≤ degree a b μ - degree a b τ := by
  let f := fun i ↦ entry μ i - entry τ i
  have hf : ∑ i, (2 * (if i ∈ S then f i else 0) - f i) =
      2 * (sumOn μ S - sumOn τ S) - (total μ - total τ) := by
    rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]
    simp only [f, sum_sub_distrib, total, sumOn]
  rw [← hf, degree, degree, ← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  dsimp only [f]
  by_cases hi : i ∈ S
  · rw [if_pos hi, abs_of_nonneg (sub_nonneg.mpr (h.1 i hi))]
    linarith [le_abs_self (entry μ i - entry (vacuum p q a b) i)]
  · rw [if_neg hi, abs_of_nonpos (sub_nonpos.mpr (h.2 i hi))]
    linarith [neg_le_abs (entry μ i - entry (vacuum p q a b) i)]

namespace Datum
variable (D : Datum)

theorem cut_univ : D.Cut univ := by
  intro μ ho
  exact (D.G.total_eq D.X D.integral ho D.lowest.1).symm.le

/-- Equation (14). -/
theorem degree_inequality {S : Finset (Index D.p D.q)} {a b : ℤ}
    (hc : D.Cut S) (h : Separates D.τ.val S a b)
    (μ : D.Weight) (ho : D.G.Occurs D.X μ) :
    0 ≤ 2 * (sumOn μ.val S - sumOn D.τ.val S) ∧
      2 * (sumOn μ.val S - sumOn D.τ.val S) ≤ degree a b μ.val - degree a b D.τ.val := by
  have htotal := D.G.total_eq D.X D.integral ho D.lowest.1
  constructor
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hc μ ho))
  · simpa only [htotal, sub_self, sub_zero] using degree_change h μ.val

theorem least_degree {S : Finset (Index D.p D.q)} {a b : ℤ}
    (hc : D.Cut S) (h : Separates D.τ.val S a b)
    (μ : D.Weight) (ho : D.G.Occurs D.X μ) :
    degree a b D.τ.val ≤ degree a b μ.val := by
  obtain ⟨h₁, h₂⟩ := D.degree_inequality hc h μ ho
  exact sub_nonneg.mp (h₁.trans h₂)

end Datum
end Upq
