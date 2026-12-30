import Upq.SideSigns

/-! # The auxiliary signs on the two angular intervals -/

noncomputable section
namespace Upq.Angular.Opposition.LowerCut
variable {n a b : ℕ} {A : Order n} {x : Row} {D R : Rows} {S : Sides n a b}
    {i : Fin a} {k : Fin b} {L : Space a} {N : Space b}
    (h : LowerCut A x D R) (hc : A.CutAt x.γ S.mark) (hd : Antitone (S.old A i k))
include h hc hd

theorem left_signs (hl : L.Simple ((S.L A).γ - box i)) :
    ((S.L A).side hl.rational (-x.γ)).Signs
      ((S.L A).restricted hl.rational.defining) x.radius := by
  have ha := (Sides.separated h hc).1
  have hs := Sides.left_sub hd
  have hb : AtMost (-x.γ) (dual D) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    rw [Row.dual_γ,neg_le_neg_iff]
    exact h.left _ hz
  apply Order.side_signs ha hs hl hb (first_auxiliary h.leftTests ha hs hl)
  rw [show (1:ℝ)+((-x.γ:ℤ):ℝ)/2-x.radius = ((1-x.u:ℤ):ℝ) by
    unfold Row.γ Row.radius Row.diameter; push_cast; ring]
  exact h.leftPoly _ ha _ hs L hl

theorem right_signs (hn : N.Simple ((S.R A).γ - box k)) :
    ((S.R A).side hn.rational x.γ).Signs
      ((S.R A).restricted hn.rational.defining) x.radius ∧
    (((S.R A).side hn.rational x.γ).cas - 1).IsPositive := by
  have ha := (Sides.separated h hc).2
  have hs := Sides.right_sub hd
  have hp := first_auxiliary h.rightTests ha hs hn
  refine ⟨Order.side_signs ha hs hn (fun y hy ↦ (h.right y hy).le) hp ?_,
    Order.casimir_strict ha hs hn h.right⟩
  rw [show (1:ℝ)+(x.γ:ℝ)/2-x.radius = (x.v:ℝ)+1 by
    unfold Row.γ Row.radius Row.diameter; push_cast; ring]
  exact h.right_poly ha hn.rational hp

end Upq.Angular.Opposition.LowerCut
