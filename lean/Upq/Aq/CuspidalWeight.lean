import Upq.Aq.CuspidalAxes
import Upq.Aq.RowCost
import Upq.Aq.MethodPairs

/-! # The compact highest weight in the real Langlands parameter -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Vogan.Data
open Angular
variable {p q : ℕ} {D : Data p q}

/-- Restriction of the fine character times the determinant of the
noncompact radical, Vogan, Proposition 6.6.2(c). -/
def circleWeight (D : Data p q) (i : D.Axis) : ℤ :=
  (D.a i.1 + D.shift D.s i.1) + (D.b i.1 + D.shift D.r i.1)

def residualWeight (D : Data p q) (u : Fin (p-q) ≃ D.Extra) : Weight (p-q) :=
  fun i ↦ D.a (u i).val + D.shift D.s (u i).val

theorem paired (D : Data p q) (i : D.Axis) :
    Blocks.characterAt D.datum i = (D.circleWeight i,D.split i / 2) := by
  refine Prod.ext ?_ rfl
  change D.angular i.1 + D.trace i.1 = D.circleWeight i
  rw [D.trace_eq,angular,circleWeight]
  ring

private theorem difference_sum (h : D.Standard) (hr : ∀ k, D.s k ≤ D.r k)
    (P : Fin D.length → Prop) [DecidablePred P] :
    (∑ j, if P j then (D.r j : ℤ) else 0) - (∑ j, if P j then (D.s j : ℤ) else 0) =
      ∑ j : D.Extra, if P j.val then (1:ℤ) else 0 := by
  let f (k : Fin D.length) : ℤ := if P k then 1 else 0
  rw [← sum_sub_distrib,← sum_subtype (p := fun j ↦ D.s j < D.r j)
    (univ.filter fun j ↦ D.s j < D.r j) (fun _ ↦ by simp) f, sum_filter]
  refine sum_congr rfl fun k _ ↦ ?_
  have := h.excess hr k
  unfold f
  split_ifs at * <;> omega

theorem Standard.residual_shift (h : D.Standard) (hr : ∀ k, D.s k ≤ D.r k)
    (u : Fin (p-q) ≃ D.Extra) (hu : StrictAnti (fun i ↦ (u i).val)) (i : Fin (p-q)) :
    D.shift D.r (u i).val - D.shift D.s (u i).val = (↑(p-q) : ℤ) - 1 - 2*i.val := by
  have he (P : Fin D.length → Prop) [DecidablePred P] :
      (∑ j, if P j then (D.r j : ℤ) else 0) - (∑ j, if P j then (D.s j : ℤ) else 0) =
        (↑(univ.filter fun j ↦ P (u j).val).card : ℤ) := by
    rw [difference_sum h hr,← u.sum_comp (fun j ↦ if P j.val then (1:ℤ) else 0)]
    exact sum_boole _ _
  rw [shift,shift,sub_sub_sub_comm,
    he (fun j ↦ j < (u i).val),he (fun j ↦ (u i).val < j)]
  rw [show (univ.filter fun j ↦ (u j).val < (u i).val) = Ioi i by
        ext j; exact (mem_filter.trans (and_iff_right (mem_univ _))).trans
          (hu.lt_iff_gt.trans mem_Ioi.symm),
      show (univ.filter fun j ↦ (u i).val < (u j).val) = Iio i by
        ext j; exact (mem_filter.trans (and_iff_right (mem_univ _))).trans
          (hu.lt_iff_gt.trans mem_Iio.symm),Fin.card_Ioi,Fin.card_Iio]
  omega

theorem Standard.residual (h : D.Standard) (hr : ∀ k, D.s k ≤ D.r k)
    (u : Fin (p-q) ≃ D.Extra) (hu : StrictAnti (fun i ↦ (u i).val)) (i : Fin (p-q)) :
    D.lambda (u i).val = (D.residualWeight u i : ℝ) + rho (p-q) i := by
  have he := h.unpaired (u i).val (u i).property.ne'
  have hs := congrArg (fun z : ℤ ↦ (z : ℝ)) (h.residual_shift hr u hu i)
  unfold lambda central angular residualWeight rho
  rw [D.trace_eq,he]
  push_cast at hs ⊢
  linarith

private theorem dominant_of_shift {n : ℕ} {w : Weight n}
    (h : StrictAnti fun i ↦ (w i : ℝ) + rho n i) : Antitone w := by
  cases n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have he := h (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have ht : w i.succ < w i.castSucc + 1 := by
      apply (Int.cast_lt (R := ℝ)).mp
      simp only [rho,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at he
      push_cast
      linarith
    omega

theorem Standard.dominant (h : D.Standard) (hr : ∀ k, D.s k ≤ D.r k)
    (u : Fin (p-q) ≃ D.Extra) (hu : StrictAnti (fun i ↦ (u i).val)) :
    Antitone (D.residualWeight u) := by
  apply dominant_of_shift
  simp only [← h.residual hr u hu]
  exact h.positive.comp_strictAnti hu

end Upq.Aq.Vogan.Data
end
