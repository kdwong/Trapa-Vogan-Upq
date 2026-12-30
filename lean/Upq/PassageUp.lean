import Upq.PassageStep

/-! # The projected upper triangle vanishes after the passage -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}

namespace Order

variable (hg : u+v = A.γ) (ht : AdmissibleTravel A.γ (a+c) (passage u v a c))
    (hm : M.Rational) {y : M.Bundle} (hy : y ∈ M.defining.weight (frontWeight A.γ (a+c)))
include hg ht hm hy

theorem travel_up_to (k : Fin (n+1)) (z : ℝ) :
    M.defining.travel A.γ (a+c) (passage u v a c) (A.labelsTo k)
      ((A.prepend (pair a c) 0).up M (frontWeight v c) z y) =
    (A.prepend (pair a c) k).up M (frontWeight v c) z
      (M.defining.travel A.γ (a+c) (passage u v a c) (A.labelsTo k) y) := by
  induction k using Fin.induction with
  | zero => rw [labels_zero]; rfl
  | succ i ih =>
    rw [labels_next,Space.travel_append,Module.End.mul_apply,Module.End.mul_apply,ih]
    exact passage_step hg ht hm (Space.travel_weight hm.defining _ _ hy) i z

theorem travel_up :
    M.component 0 (M.defining.travel A.γ (a+c) (passage u v a c) A.labels
      ((A.prepend (pair a c) 0).up M (frontWeight v c) c y)) = 0 := by
  have e := travel_up_to hg ht hm hy (Fin.last n) c
  rw [labels_last] at e
  rw [e,up_apply,front_zero,Fin.sum_univ_succ]
  simp [fun i ↦ earlier_asymm (A.prepend_finish (pair a c) i)]

end Order
end Upq.Angular
