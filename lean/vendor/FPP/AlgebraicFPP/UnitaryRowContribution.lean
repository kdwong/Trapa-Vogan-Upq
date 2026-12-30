import AlgebraicFPP.UnitaryNoncompactCount
import AlgebraicFPP.Symplectic.OrderedSlotRho

/-! Decomposition of the compact Weyl vector by blocks. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

open private ClassicalFPP.UnitaryBlockDatum.cmpWeight
  ClassicalFPP.UnitaryBlockDatum.cmpWeight_sum from AlgebraicFPP.Symplectic.OrderedSlotRho
open private ClassicalFPP.UnitaryBlockDatum.fibre_count from AlgebraicFPP.UnitaryNoncompactCount

/-- The contribution of the other blocks in one compact row to
twice the compact Weyl vector. -/
def rowContribution (b : Fin n → Fin m) (k : Fin m) : ℝ :=
  ∑ j, ((if b j < k then 1 else 0) - (if k < b j then 1 else 0))

theorem rowContribution_eq (b : Fin n → Fin m) (s : Fin m → ℕ)
    (hs : ∀ k, (Finset.univ.filter fun j ↦ b j = k).card = s k) (k : Fin m) :
    rowContribution b k = (∑ j, if j < k then (s j : ℝ) else 0) -
      ∑ j, if k < j then (s j : ℝ) else 0 := by
  unfold rowContribution
  rw [Finset.sum_sub_distrib]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_sum,apply_ite Complex.ofReal,
    Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_zero]
  exact congrArg₂ (· - ·) (ClassicalFPP.UnitaryBlockDatum.fibre_count b s hs (fun j ↦ j < k))
    (ClassicalFPP.UnitaryBlockDatum.fibre_count b s hs (fun j ↦ k < j))

/-- The contribution within each block pairs nonnegatively with
any dominant row. A blockwise constant can be subtracted freely. -/
theorem within_row_estimate (b : Fin n → Fin m) (hb : Antitone b) (a : Fin m → ℝ)
    (x : Fin n → ℝ) (hx : Antitone x) :
    0 ≤ ∑ i, (x i - a (b i)) *
      ((n : ℝ) - 1 - 2 * i.val - rowContribution b (b i)) ∧
    ((∑ i, (x i - a (b i)) *
      ((n : ℝ) - 1 - 2 * i.val - rowContribution b (b i))) = 0 →
      ∀ i j, b i = b j → x i = x j) := by
  let f (i j : Fin n) := (x i - a (b i)) * (-ClassicalFPP.UnitaryBlockDatum.cmpWeight i j - ClassicalFPP.UnitaryBlockDatum.cmpWeight (b i) (b j))
  have h₁ (i j : Fin n) (h : i < j) : 0 ≤ f i j + f j i := by
    rcases (hb h.le).lt_or_eq with he|he
    · simp [f,ClassicalFPP.UnitaryBlockDatum.cmpWeight,h,h.not_gt,he,he.not_gt]
    have hn := hx h.le
    simp only [f,ClassicalFPP.UnitaryBlockDatum.cmpWeight,h,h.not_gt,he,lt_self_iff_false,if_false,if_true]
    linarith
  have h₂ (i j : Fin n) : 0 ≤ f i j + f j i := by
    rcases lt_trichotomy i j with h|h|h
    · exact h₁ i j h
    · subst j
      simp [f,ClassicalFPP.UnitaryBlockDatum.cmpWeight]
    rw [add_comm]
    exact h₁ j i h
  have he (i : Fin n) : ∑ j, f i j =
      (x i - a (b i)) * ((n : ℝ) - 1 - 2 * i.val - rowContribution b (b i)) := by
    simp only [f,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_neg_distrib,ClassicalFPP.UnitaryBlockDatum.cmpWeight_sum]
    change (x i - a (b i)) * (-(2 * (i.val : ℝ) + 1 - n) - rowContribution b (b i)) = _
    ring
  have hn := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ h₂ i j
  simp only [Finset.sum_add_distrib] at hn
  have hc : (∑ i, ∑ j, f j i) = ∑ j, ∑ i, f j i := Finset.sum_comm
  rw [hc] at hn
  simp_rw [he] at hn
  refine ⟨by linarith only [hn],?_⟩
  intro hz
  have ht : ∑ i, ∑ j, (f i j + f j i) = 0 := by
    simp only [Finset.sum_add_distrib]
    rw [hc]
    simp_rw [he]
    exact (congrArg₂ (· + ·) hz hz).trans (add_zero _)
  have hu (i j : Fin n) : f i j + f j i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ h₂ i t)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        Finset.sum_nonneg (fun t _ ↦ h₂ a t))).mp ht i (Finset.mem_univ i))
      j (Finset.mem_univ j)
  have hf (i j : Fin n) (h : i < j) (e : b i = b j) : x i = x j := by
    have hu' := hu i j
    simp only [f,ClassicalFPP.UnitaryBlockDatum.cmpWeight,h,h.not_gt,e,
      lt_self_iff_false,if_true,if_false] at hu'
    linarith only [hu']
  intro i j heq
  rcases lt_trichotomy i j with lt|eq|gt
  · exact hf i j lt heq
  · exact congrArg x eq
  · exact (hf j i gt heq.symm).symm

theorem within_row_pairing (b : Fin n → Fin m) (hb : Antitone b) (a : Fin m → ℝ)
    (x : Fin n → ℝ) (hx : Antitone x) :
    0 ≤ ∑ i, (x i - a (b i)) *
      ((n : ℝ) - 1 - 2 * i.val - rowContribution b (b i)) :=
  (within_row_estimate b hb a x hx).1

end UnitaryBlockDatum

end ClassicalFPP
