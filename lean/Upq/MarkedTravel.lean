import Upq.MarkedCrossing

/-! # Transport of the quadratic polynomial along either part of a passage -/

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

variable (hg : u+v = A.γ) (hs : a+c = x.γ) (hm : M.Rational)
    {y : M.Bundle} (hy : y ∈ M.defining.weight (frontWeight A.γ x.γ))
include hg hs hm hy

theorem marked_across (ht : ∀ i, 0 ≤ passage u v a c i) (z : ℝ) :
    M.defining.travel A.γ x.γ (passage u v a c) A.labels (A.marked M x u v a c 0 z y) =
    A.marked M x u v a c (Fin.last n) z
      (M.defining.travel A.γ x.γ (passage u v a c) A.labels y) := by
  rw [← A.labels_last]
  generalize Fin.last n = j
  induction j using Fin.induction with
  | zero => rw [labels_zero]; rfl
  | succ i ih =>
    rw [labels_next,travel_append,Module.End.mul_apply,Module.End.mul_apply,ih]
    exact marked_right hg hs hm (travel_weight hm.defining _ _ hy) i (ht _) z

variable (hb : ∀ j, A.γ j ≤ x.γ)
include hb

theorem marked_before (ht : ∀ i ∈ A.labelsTo k, passage u v a c i ≤ 0) (z : ℝ) :
    M.defining.travel A.γ x.γ (-passage u v a c) (A.labelsTo k).reverse
      (A.marked M x u v a c k z y) =
    A.marked M x u v a c 0 z
      (M.defining.travel A.γ x.γ (-passage u v a c) (A.labelsTo k).reverse y) := by
  induction k using Fin.induction generalizing y with
  | zero => rw [labels_zero,List.reverse_nil]; rfl
  | succ i ih =>
    rw [labels_next] at ht ⊢
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,travel,Module.End.mul_apply,
      Module.End.mul_apply,Pi.neg_apply,marked_left hg hs hm hy hb i (ht _ (by simp))]
    exact ih (hm.defining.exchange_stable _ _ _ hy) (fun j hj ↦ ht j (List.mem_append_left _ hj))

theorem marked_after (ht : ∀ i ∈ A.labelsFrom k, passage u v a c i ≤ 0) (z : ℝ) :
    M.defining.travel A.γ x.γ (-passage u v a c) (A.labelsFrom k).reverse
      (A.marked M x u v a c (Fin.last n) z y) =
    A.marked M x u v a c k z
      (M.defining.travel A.γ x.γ (-passage u v a c) (A.labelsFrom k).reverse y) := by
  induction k using Fin.reverseInduction with
  | last => rw [from_last,List.reverse_nil]; rfl
  | cast i ih =>
    rw [from_next] at ht ⊢
    rw [List.reverse_cons,travel_append,Module.End.mul_apply,Module.End.mul_apply,
      ih (fun j hj ↦ ht j (List.mem_cons_of_mem _ hj))]
    exact marked_left hg hs hm (travel_weight hm.defining _ _ hy) hb i (ht _ List.mem_cons_self) z

end Order
end Upq.Angular
