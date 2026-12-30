import Upq.Covariance

/-! # Invariance of the elementary operators in equation (3) -/

noncomputable section
namespace Upq.Kernel
open TensorPair Upq.Compact
variable {p q : ℕ}

theorem invariant_first : Invariant (first (e (p := p) (q := q))) := by
  apply invariant_of_intertwines
  rw [first_evaluation]
  apply first_intertwines (units_bracket _)
  exact Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))

theorem invariant_second : Invariant (second (e (p := p) (q := q))) := by
  apply invariant_of_intertwines
  rw [second_evaluation]
  apply second_intertwines (units_bracket _)
  exact Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))

theorem invariant_first_sign : Invariant (first (diagonal sign) : Array p q) := by
  apply invariant_of_intertwines
  rw [first_diagonal]
  apply first_intertwines (units_bracket _)
  exact Algebra.subset_adjoin (by simp)

theorem invariant_second_sign : Invariant (second (diagonal sign) : Array p q) := by
  apply invariant_of_intertwines
  rw [second_diagonal]
  apply second_intertwines (units_bracket _)
  exact Algebra.subset_adjoin (by simp)

theorem invariant_contraction : Invariant (contraction (Index p q) (UEA p q)) := by
  apply invariant_of_intertwines
  rw [contraction_evaluation]
  rintro ⟨⟨a,b⟩,_⟩ x
  funext i j
  simp only [diagonalUnits]
  rw [contract_apply,trace_coupled,coupled_apply]
  simp only [contract_apply, eq_comm (a := a) (b := j)]
  split_ifs <;> simp_all

theorem invariant_scalar {u : UEA p q} (h : Centralizes u) :
    Invariant (scalar u : Array p q) := by
  apply invariant_of_intertwines
  have eq : evaluate (Algebra.lmul ℂ _) (scalar u : Array p q) =
      ((Algebra.lmul ℂ _ u).compLeft _).compLeft _ :=
    LinearMap.ext fun x ↦ funext fun i ↦ funext fun j ↦ scalar_evaluation _ _ _ _ _
  rw [eq]
  exact (h.intertwines _).coupled_map

end Upq.Kernel
