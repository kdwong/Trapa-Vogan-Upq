import Upq.Determinant
import Upq.CompactSigns

/-! # The opposition factors are unchanged by translation -/

noncomputable section
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ}
namespace Space
variable (L : Space n) (r : ℤ) (γ : Weight n)

/-- The product for an arbitrary prescribed compact character γ. -/
def product : List (Order.Crossing n) → Module.End ℂ L.V
  | [] => 1
  | c :: w => product w * L.exchange γ c.i c.j c.x

theorem twist_exchange {i j : Fin n} (h : i ≠ j) (t : ℝ) :
    (L.twist r).exchange (translate γ r) i j t = L.exchange γ i j t := by
  have he : (L.twist r).raise (translate γ r) i j = L.raise γ i j := by
    have h₁ : (L.twist r).E i j = L.E i j := LinearMap.ext (L.twist_off r h)
    have h₂ : (L.twist r).E j i = L.E j i := LinearMap.ext (L.twist_off r h.symm)
    unfold raise
    rw [h₁,h₂]
    simp [translate]
  have hd : diff (translate γ r) i j = diff γ i j := by
    simp [diff,translate]
  unfold exchange
  rw [hd]
  congr 1
  rw [he]

theorem twist_product (w : List (Order.Crossing n)) (hw : ∀ c ∈ w, c.i ≠ c.j) :
    (L.twist r).product (translate γ r) w = L.product γ w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [product,product,ih (fun d hd ↦ hw d (List.mem_cons_of_mem c hd)),
      L.twist_exchange r γ (hw c List.mem_cons_self)]

end Space

namespace Order
variable (A : Order n) (L : Space n)

theorem operator_eq (w : List (Crossing n)) : A.operator L w = L.product A.γ w := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [operator,Space.product,ih]

def AtCharacter (γ : Weight n) : Prop :=
  ∀ v ∈ L.weight γ, 0 ≤ (⟪L.product γ A.word v,v⟫_ℂ).re

theorem translated {D : Rows} (ha : A.Presents D) (r : ℤ) (γ : Weight n) :
    A.AtCharacter (L.twist r) (translate γ r) ↔ A.AtCharacter L γ := by
  have he := L.twist_product r γ A.word (fun c hc ↦ (A.regular ha c hc).1)
  unfold AtCharacter
  rw [he]
  exact forall_congr' fun v ↦ imp_congr (L.twist_weight r γ v) Iff.rfl

theorem at_angular : A.AtCharacter L A.γ ↔ A.Nonnegative L := by
  unfold AtCharacter Nonnegative H
  rw [operator_eq]

end Order
end Upq.Angular
