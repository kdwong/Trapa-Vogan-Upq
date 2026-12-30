import Upq.PassageSegments

/-! # A single crossing of the marked row in either direction -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}

theorem Space.Rational.exchange_flip (hl : L.Rational) {i j : Fin n}
    (hij : i ≠ j) (ha : η j ≤ η i) {x : L.V} (hx : x ∈ L.weight η) (z : ℝ) :
    L.exchange η j i z x = L.exchange η i j z x := by
  have hd : Space.diff η j i = Space.diff η i j := by
    unfold Space.diff
    rw [← neg_sub,Int.natAbs_neg]
  obtain ⟨v,hv,he⟩ := hl.strings hij hx
  rw [← hv,map_sum,map_sum]
  apply sum_congr rfl
  intro k _
  obtain ⟨m,hm⟩ := he k
  have hm' : L.String η j i m (v k) := by
    refine ⟨hm.1,?_⟩
    rw [hl.casimir_of_ge ha hm.1,hd,← Module.End.mul_apply,← hl.casimir_of_le ha,hm.2]
  rw [hm'.exchange,hm.exchange,hd]

namespace Order
open Space
variable {x : Row} (hg : u+v = A.γ) (hs : a+c = x.γ)
    (hm : M.Rational) {y : M.Bundle} (hy : y ∈ M.defining.weight (frontWeight A.γ x.γ))
include hg hs
theorem marked_sum (k : Fin (n+1)) :
    frontWeight u a + frontWeight v c = (A.prepend x k).γ := by
  rw [prepend_γ,← hg,← hs]
  funext j
  induction j using Fin.cases <;> simp

include hm hy
theorem marked_right (i : Fin n) (ht : 0 ≤ passage u v a c (A.σ i)) (z : ℝ) :
    M.defining.exchange (frontWeight A.γ x.γ) 0 (A.σ i).succ (passage u v a c (A.σ i))
      (A.marked M x u v a c i.castSucc z y) =
    A.marked M x u v a c i.succ z
      (M.defining.exchange (frontWeight A.γ x.γ) 0 (A.σ i).succ (passage u v a c (A.σ i)) y) := by
  let B := A.prepend x i.castSucc
  have he := B.oriented_swap (marked_sum hg hs i.castSucc) B.σ i.castSucc i.succ rfl
    (by rw [show B.σ = (A.prepend x i.castSucc).σ from rfl,prepend_new_label,prepend_adjacent]
        exact sub_nonneg.mp ht)
    hm (by rw [show B.γ = _ from A.prepend_γ x i.castSucc]; exact hy) z
  unfold B at he
  rw [prepend_γ,prepend_swap,prepend_adjacent,prepend_new_label] at he
  exact he

theorem marked_left (hb : ∀ j, A.γ j ≤ x.γ) (i : Fin n)
    (ht : passage u v a c (A.σ i) ≤ 0) (z : ℝ) :
    M.defining.exchange (frontWeight A.γ x.γ) 0 (A.σ i).succ (-passage u v a c (A.σ i))
      (A.marked M x u v a c i.succ z y) =
    A.marked M x u v a c i.castSucc z
      (M.defining.exchange (frontWeight A.γ x.γ) 0 (A.σ i).succ (-passage u v a c (A.σ i)) y) := by
  let B := A.prepend x i.castSucc
  have he := B.oriented_swap (marked_sum hg hs i.castSucc) (B.σ * swap i.castSucc i.succ)
    i.castSucc i.succ rfl
    (by simp only [B,Perm.mul_apply,swap_apply_right,swap_apply_left,prepend_new_label,prepend_adjacent]
        exact sub_nonpos.mp ht)
    hm (by rw [show B.γ = _ from A.prepend_γ x i.castSucc]; exact hy) z
  unfold B at he
  rw [mul_assoc,swap_mul_self,mul_one,Perm.mul_apply,Perm.mul_apply,swap_apply_left,swap_apply_right,
    prepend_γ,prepend_adjacent,prepend_new_label,prepend_swap] at he
  have hh : frontWeight A.γ x.γ (A.σ i).succ ≤ frontWeight A.γ x.γ 0 := by
    rw [front_zero,front_old]
    exact hb _
  rw [← hm.defining.exchange_flip (Fin.succ_ne_zero _).symm hh
        (A.marked_weight _ _ _ _ _ _ _ hm hy),
      ← hm.defining.exchange_flip (Fin.succ_ne_zero _).symm hh hy,passage,neg_sub]
  exact he

end Order
end Upq.Angular
