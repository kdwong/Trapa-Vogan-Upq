import Upq.SingularPassage
import Upq.MarkedApproach

/-! # The return with all signs reversed -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}
variable {x : Row} {k : Fin (n+1)}

def throughCut (A : Order n) (x : Row) (k : Fin (n+1)) (M : Space (n+1)) :=
  A.returning M x.u x.v (A.labelsFrom k) * A.approach x k M

theorem return_polynomial (ha : A.Presents D)
    (hs : A.SplitAt A.upperEnd A.lowerEnd x.u x.v (A.labelsTo k) (A.labelsFrom k))
    (hm : M.Rational) {y : M.Bundle} (hy : y ∈ M.defining.weight (frontWeight A.γ x.γ))
    (z : ℝ) :
    A.returning M.defining x.u x.v (A.labelsFrom k) ((A.prepend x 0).P M z y) =
    A.marked M x A.lowerEnd A.upperEnd x.v x.u k z
      (A.returning M.defining x.u x.v (A.labelsFrom k) y) := by
  have hg : A.lowerEnd + A.upperEnd = A.γ := (add_comm _ _).trans hs.sum
  have ht (i) (hi : i ∈ A.labelsFrom k) : passage A.lowerEnd A.upperEnd x.v x.u i ≤ 0 := by
    apply neg_nonneg.mp
    rw [← Pi.neg_apply,negative_passage]
    apply hs.later
    intro h
    have hd := A.labels_nodup
    rw [hs.labels,List.nodup_append] at hd
    exact hd.2.2 i h i hi rfl
  have hv := A.tail_opposition_weight hm.defining hy
  have hlast := marked_after hg (show x.v+x.u = x.γ from add_comm _ _) hm
    (travel_weight hm.defining (passage A.lowerEnd A.upperEnd x.u x.v) A.labels hv)
    hs.leading ht z
  rw [negative_passage] at hlast
  rw [returning,← show x.γ = x.u+x.v from rfl,Module.End.mul_apply,Module.End.mul_apply,old_opposite ha hm z hy,
    marked_across hg rfl hm hv (A.positive_passage x),marked_sign]
  exact hlast

theorem cut_polynomial (ha : A.Presents D) (hh : ∀ i, A.γ i ≤ x.γ)
    (hp : (A.prepend x k).Presents (x ::ₘ D)) (hm : M.Rational)
    {y : M.Bundle} (hy : y ∈ M.defining.weight (A.prepend x k).γ) (z : ℝ) :
    A.throughCut x k M.defining ((A.prepend x k).P M z y) =
    A.marked M x A.lowerEnd A.upperEnd x.v x.u k z (A.throughCut x k M.defining y) := by
  rw [throughCut,Module.End.mul_apply,Module.End.mul_apply,approach_polynomial hh hp hm hy]
  exact return_polynomial ha (presents_split hh hp) hm (approach_weight hm.defining hy) z

end Order
end Upq.Angular
