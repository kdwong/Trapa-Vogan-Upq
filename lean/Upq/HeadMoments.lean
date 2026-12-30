import Upq.FrontOrientation
import Upq.OrientedPowers
import Upq.HeadProduct

/-! # Moving and reversing a row in a matrix coefficient -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
variable {x : Row} (F : L.HeadMap M.defining x.γ) (hm : M.Rational)
    (hb : ∀ i, A.γ i ≤ x.γ) {p q : L.V} (hp : p ∈ L.weight A.γ) (hq : q ∈ L.weight A.γ)
include hm hb hp hq

theorem move_head_one {a c : ℤ} (h : a+c = x.γ) (i : Fin n) (z : ℝ) (m : ℕ) :
    ⟪(A.frontP x a c i.castSucc M z ^ m) (F.f p),F.f q⟫_ℂ =
    ⟪(A.frontP x a c i.succ M z ^ m) (F.f p),F.f q⟫_ℂ := by
  let B := A.prepend x i.castSucc
  have hw : F.f p ∈ M.defining.weight B.γ := by
    rw [show B.γ = _ from A.prepend_γ x i.castSucc]
    exact F.weight hp
  have he := B.swap_moments (A.front_sum x a c i.castSucc h) B.σ i.castSucc i.succ rfl hm
    hw (y := F.f q)
    (fun t ↦ by
      dsimp only [B]
      rw [A.prepend_adjacent,A.prepend_new_label,A.prepend_γ]
      exact ⟨F.head_first hb _ _ _,F.head_first hb _ _ _⟩)
    (fun t ↦ by
      dsimp only [B]
      rw [A.prepend_adjacent,A.prepend_new_label,A.prepend_γ]
      exact ⟨F.head_second hm.defining hb _ _ hp,F.head_second hm.defining hb _ _ hq⟩) z m
  dsimp only [B] at he
  rw [A.prepend_swap x] at he
  exact he

theorem move_head {a c : ℤ} (h : a+c = x.γ) (k : Fin (n+1)) (z : ℝ) (m : ℕ) :
    ⟪(A.frontP x a c k M z ^ m) (F.f p),F.f q⟫_ℂ =
    ⟪(A.frontP x a c 0 M z ^ m) (F.f p),F.f q⟫_ℂ := by
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih => exact (move_head_one F hm hb hp hq h i z m).symm.trans ih

theorem signed_moments {a c : ℤ} (h : x.u = a ∧ x.v = c ∨ x.u = c ∧ x.v = a)
    (k : Fin (n+1)) (z : ℝ) (m : ℕ) :
    ⟪((A.prepend x k).P M z ^ m) (F.f p),F.f q⟫_ℂ =
    ⟪(A.frontP x a c 0 M z ^ m) (F.f p),F.f q⟫_ℂ := by
  rw [A.prepend_P,move_head F hm hb hp hq (show x.u+x.v = x.γ from rfl)]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · rw [← move_head F hm hb hp hq (show x.u+x.v = x.γ from rfl) (Fin.last n),
      A.finish_swap,move_head F hm hb hp hq (show x.v+x.u = x.γ from add_comm _ _)]

end Order
end Upq.Angular
