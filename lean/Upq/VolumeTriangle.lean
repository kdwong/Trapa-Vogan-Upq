import Upq.VolumeDiagonal
import Upq.CofactorStep

/-! # A triangular product on the highest exterior power of the defining module -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {L : Space (n+1)} {u v : Weight (n+1)} {A : Order (n+1)}
namespace Order
variable {D : Rows} {i j : Fin (n+1)} {x : (L.power (n+1)).V}

theorem entry_sublines (A : Order (n+1)) (hs : L.Signed (d := n+1) (-1) x)
    (u : Weight (n+1)) (z : ℝ) (l : List (Fin (n+1))) (hl : l.Pairwise (· < ·)) :
    L.entry A.σ (A.sublines L u (fun k ↦ z-k.val) l x) =
      (l.map (fun k ↦ (z:ℂ) - u (A.σ k))).prod • L.entry A.σ x := by
  induction l with
  | nil => simp [sublines]
  | cons i l ih =>
    obtain ⟨hi,hp⟩ := List.pairwise_cons.mp hl
    rw [sublines_apply,diagonal_line ((A.alternating_above hs).sublines _ _ _)
      (i := i) (z := z) (u := u) (by
        intro k hk
        have h₁ : i ∉ l := fun h ↦ lt_irrefl _ (hi _ h)
        have h₂ : k ∉ l := fun h ↦ hk.not_gt (hi _ h)
        rw [sublines_swap _ _ _ h₁ h₂,hs.negated hk.ne',map_neg]),
      ih hp,List.map_cons,List.prod_cons,mul_smul]

theorem LinearExchange.volume (he : A.LinearExchange u) (hl : L.Rational)
    (hx : x ∈ (L.power (n+1)).weight A.γ) (hs : L.Signed (d := n+1) (-1) x) (z : ℝ) :
    A.lines L u (fun i : Fin (n+1) ↦ z-i.val) x =
      (∏ i, ((z:ℂ)-u i)) • x := by
  refine (he.alternating hl hx hs z).top_ext (hs.scale _) A.σ ?_
  have h := A.entry_sublines hs u z _ (List.pairwise_lt_finRange (n+1))
  rw [lines,List.ofFn_eq_map,map_smul]
  refine h.trans ?_
  have e := A.labels_product (fun k ↦ (z:ℂ) - u k)
  rw [labels,List.map_map] at e
  exact congrArg (fun c : ℂ ↦ c • L.entry A.σ x) e

end Order
end Upq.Angular
