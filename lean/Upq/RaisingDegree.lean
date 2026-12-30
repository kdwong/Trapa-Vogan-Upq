import Upq.Columns
import Upq.CompactTheory

/-! # A raising operator across a vacuum entry increases degree -/

noncomputable section
open ClassicalFPP Finset
namespace Upq
variable {p q r s : ℕ}

/-- Total number of boxes in the four partitions. -/
def Shape.size (Q : Shape p q) : ℝ :=
  ((∑ i, |Q.pos.val.top i|) + ∑ i, |Q.neg.val.bottom i|) +
    ((∑ i, |Q.pos.val.bottom i|) + ∑ i, |Q.neg.val.top i|)

theorem Shape.target_degree (Q : Shape p q) (hr : p+q ≤ r) (hs : p+q ≤ s) :
    degree 0 (q-p) (Q.target r s).val = Q.size := by
  simp only [degree_eq, target, Int.cast_zero, sub_zero, Int.cast_sub, Int.cast_natCast,
    sub_sub_eq_add_sub, sub_add_cancel, add_sub_cancel_right]
  exact congrArg₂ (· + ·) (sum_attachEnds hr _ _ (fun _ x ↦ |x|) (by simp))
    (sum_attachEnds (show q+p ≤ s by omega) _ _ (fun _ x ↦ |x|) (by simp))

theorem vacuum_precedes (a b : ℤ) {i j : Index r s} (h : Precedes i j) :
    entry (vacuum r s a b) i = entry (vacuum r s a b) j := by
  cases i <;> cases j <;> first | rfl | exact False.elim h

theorem raising_degree (a b : ℤ) (η : Dominant r s) {i j : Index r s}
    (hij : Precedes i j) (hne : i ≠ j)
    (h : entry η.val i = entry (vacuum r s a b) i ∨ entry η.val j = entry (vacuum r s a b) j) :
    degree a b (transfer η.val i j) = degree a b η.val + 2 := by
  let c := vacuum r s a b
  have hi : 0 ≤ entry η.val i - entry c i := by
    rcases h with h|h <;> unfold c <;> linarith [entry_antitone η hij, vacuum_precedes a b hij]
  have hj : entry η.val j - entry c j ≤ 0 := by
    rcases h with h|h <;> unfold c <;> linarith [entry_antitone η hij, vacuum_precedes a b hij]
  have he (k : Index r s) :
      |entry (transfer η.val i j) k - entry c k| = |entry η.val k - entry c k| +
        (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    rw [entry_transfer]
    by_cases hki : k = i
    · subst k
      simp only [if_true, if_neg hne, sub_zero, add_zero]
      rw [abs_of_nonneg hi, abs_of_nonneg (by linarith)]
      ring
    by_cases hkj : k = j
    · subst k
      simp only [if_true, if_neg hne.symm, add_zero]
      rw [abs_of_nonpos hj, abs_of_nonpos (by linarith)]
      ring
    simp [hki,hkj]
  unfold degree
  rw [sum_congr rfl (fun k _ ↦ he k), sum_add_distrib, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true, c]
  ring

namespace Compact
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def HasWeight (E : Action r s V) (η : UnitaryWeight r s) (v : V) : Prop :=
  ∀ i, E i i v = (entry η i : ℂ) • v

theorem raised_weight {E : Action r s V} (he : Rational E) {η : UnitaryWeight r s} {v : V}
    (h : HasWeight E η v) {i j : Index r s} (hij : sign i = sign j) :
    HasWeight E (transfer η i j) (E i j v) := by
  intro k
  have hb := he.bracket k k i j rfl hij v
  rw [h k, map_smul] at hb
  rw [sub_eq_iff_eq_add.mp hb, entry_transfer]
  split_ifs <;> subst_vars <;> simp [add_smul, sub_smul] <;> abel

end Compact
end Upq
