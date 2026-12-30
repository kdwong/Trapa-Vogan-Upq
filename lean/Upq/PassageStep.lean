import Upq.Passage
import Upq.FrontOrientation

/-! # The upper triangle follows the moving label -/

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

theorem passage_step (i : Fin n) (z : ℝ) :
    M.defining.exchange (frontWeight A.γ (a+c)) 0 (A.σ i).succ (passage u v a c (A.σ i))
      ((A.prepend (pair a c) i.castSucc).up M (frontWeight v c) z y) =
    (A.prepend (pair a c) i.succ).up M (frontWeight v c) z
      (M.defining.exchange (frontWeight A.γ (a+c)) 0 (A.σ i).succ (passage u v a c (A.σ i)) y) := by
  let B := A.prepend (pair a c) i.castSucc
  have he : frontWeight u a + frontWeight v c = B.γ := by
    rw [front_pair,← hg]
    funext j
    induction j using Fin.cases <;> simp
  have ht' : orientationRadius (frontWeight u a) (frontWeight v c) (B.σ i.castSucc) -
      orientationRadius (frontWeight u a) (frontWeight v c) (B.σ i.succ) = passage u v a c (A.σ i) := by
    simp only [B,prepend_new_label,prepend_adjacent,orientationRadius,front_zero,front_old,passage]
  have hr := B.up_swap_regular he B.σ i.castSucc i.succ rfl
    (by simp only [B,front_pair,prepend_adjacent,prepend_new_label,front_zero,front_old]
        exact ht.leading _)
    (by rw [ht']; simp only [B,front_pair,prepend_adjacent,prepend_new_label]; exact ht.gap _)
    hm (by rw [front_pair]; exact hy) z
  rw [ht'] at hr
  unfold B at hr
  rw [front_pair,prepend_swap,prepend_adjacent,prepend_new_label] at hr
  exact hr

end Order
end Upq.Angular
