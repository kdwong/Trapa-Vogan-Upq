import Upq.JointUnit

/-! # Selecting a joint eigenvector by Parseval's identity -/

noncomputable section
open LinearMap Module.End
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def crossingPair (w v x : V) : ℝ := (⟪w,x⟫_ℂ * ⟪x,v⟫_ℂ).re

theorem choose_joint {A B : Module.End ℂ V} (ha : A.IsSymmetric)
    (hb : B.IsSymmetric) (hc : Commute A B) (w v : V) (hp : 0 < (⟪w,v⟫_ℂ).re) :
    ∃ x, UnitLine A B x ∧ (⟪w,v⟫_ℂ).re ≤ Module.finrank ℂ V * crossingPair w v x := by
  classical
  obtain ⟨ι,hi,e,he⟩ := joint_basis ha hb hc
  have eq : ∑ i, crossingPair w v (e i) = (⟪w,v⟫_ℂ).re := by
    simp only [crossingPair,← Complex.re_sum,e.sum_inner_mul_inner]
  have hn : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at eq
    exact hp.ne eq
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image _ (fun i ↦ crossingPair w v (e i)) hn
  refine ⟨e i,he i,?_⟩
  rw [Module.finrank_eq_card_basis e.toBasis,← eq]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum hm

end Upq.Hermitian
