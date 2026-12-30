import Upq.BendDouble

/-! # Counting the terms of the matrix unit commutator -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A) {V : Type} [AddCommGroup V] [Module ℂ V]

theorem earlier_trichotomy (i k : Fin n) : A.earlier i k ∨ i = k ∨ A.earlier k i := by
  simpa only [earlier,A.σ.symm.injective.eq_iff] using lt_trichotomy (A.σ.symm i) (A.σ.symm k)

omit [Module ℂ V] in
theorem sum_around (k : Fin n) (f : Fin n → V) :
    ∑ i, f i = (∑ i with A.earlier i k, f i) + f k + ∑ i with A.earlier k i, f i := by
  have he : f k = ∑ i, if i = k then f i else 0 := by simp
  conv_rhs => arg 1; arg 2; rw [he]
  rw [sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases A.earlier_trichotomy i k with h|rfl|h
  · have hn : i ≠ k := fun e ↦ A.not_earlier_self k (e ▸ h)
    simp [h,hn,earlier_asymm h]
  · simp [not_earlier_self]
  · have hn : i ≠ k := fun e ↦ A.not_earlier_self k (e ▸ h)
    simp [h,hn,earlier_asymm h]

theorem count_correction (k : Fin n) (f : Fin n → V) :
    (∑ s with A.earlier s k, ∑ i with A.earlier s i, f i) =
    (∑ i with A.earlier i k, A.place i • f i) + A.place k • f k +
    ∑ i with A.earlier k i, A.place k • f i := by
  have ee (s : Fin n) := sum_filter (s := univ) (fun i ↦ A.earlier s i) f
  simp_rw [ee]
  rw [sum_comm,A.sum_around k]
  have hc (j : Fin n) (w : V) : (∑ s with A.earlier s j, w) = A.place j • w := by
    rw [sum_const,card_before,place,Nat.cast_smul_eq_nsmul]
  congr 1
  · congr 1
    · refine sum_congr rfl fun i hi ↦ ?_
      rw [← hc]
      simp only [← sum_filter]
      congr 1
      ext s
      simp only [mem_filter,mem_univ,true_and]
      exact and_iff_right_of_imp (fun h ↦ lt_trans h (mem_filter.mp hi).2)
    · rw [← hc]
      exact sum_congr rfl fun s hs ↦ if_pos (mem_filter.mp hs).2
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [← hc]
    exact sum_congr rfl fun s hs ↦ if_pos (lt_trans (mem_filter.mp hs).2 (mem_filter.mp hi).2)

end Order
end Upq.Angular
