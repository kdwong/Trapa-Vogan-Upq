import Upq.Travel

/-! # The first component after a complete sequence of exchanges -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {t : Fin n → ℝ} {w : List (Fin n)}

structure AdmissibleTravel (η : Weight n) (b : ℤ) (t : Fin n → ℝ) : Prop where
  leading : ∀ i, η i ≤ b
  regular : ∀ i, 0 < t i + ((b:ℝ) - η i)/2 + 1

theorem AdmissibleTravel.next (h : AdmissibleTravel η b t) :
    AdmissibleTravel η (b+1) (fun i ↦ t i-1/2) := by
  refine ⟨fun i ↦ by have := h.leading i; omega,?_⟩
  intro i
  push_cast
  linarith [h.regular i]

theorem AdmissibleTravel.gap (h : AdmissibleTravel η b t) (j : Fin n) :
    0 < t j + Space.diff (frontWeight η b) 0 j.succ/2 + 1 := by
  have he : (Space.diff (frontWeight η b) 0 j.succ : ℝ) = (b:ℝ)-η j := by
    rw [Space.diff,front_zero,front_old,← Int.cast_sub,
      ← Int.natAbs_of_nonneg (sub_nonneg.mpr (h.leading j)),Int.cast_natCast]
    simp
  rw [he]
  exact h.regular _

theorem Space.travel_projection (hm : M.Rational) (ht : AdmissibleTravel η b t)
    (hw : w.Nodup) {v : M.Bundle} (hv : v ∈ M.defining.weight (frontWeight η (b+1)))
    (h₀ : ∀ i ∈ w, M.component (Fin.succ i) v = 0) :
    M.component 0 (M.defining.travel η (b+1) (fun i ↦ t i-1/2) w v) =
      M.travel η b t w (M.component 0 v) := by
  induction w generalizing v with
  | nil => rfl
  | cons j w ih =>
    rw [List.nodup_cons] at hw
    rw [travel,travel,Module.End.mul_apply,Module.End.mul_apply,
      ih hw.2 (hm.defining.exchange_stable _ _ _ hv)]
    · rw [front_step] at hv ⊢
      rw [head_component hm (Fin.succ_ne_zero j).symm
        (by rw [front_old,front_zero]; exact ht.leading _) hv (h₀ _ List.mem_cons_self) (ht.gap j)]
    · intro i hi
      have he : i ≠ j := fun e ↦ hw.1 (e ▸ hi)
      rw [outside_component hm (Fin.succ_ne_zero _) (Fin.succ_injective _ |>.ne he),
        h₀ i (List.mem_cons_of_mem _ hi),map_zero]

end Upq.Angular
