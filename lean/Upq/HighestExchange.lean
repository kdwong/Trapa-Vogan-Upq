import Upq.TwistExchange
import Upq.CompactRoots

/-! # Normalization on the highest weight line -/

noncomputable section
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {γ : Weight n} {x : L.V}

theorem highest_fixed (h : L.Rational) (ha : Antitone γ) (hx : x ∈ L.weight γ)
    (hk : ∀ i j, i < j → L.E i j x = 0) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    L.exchange γ i j t x = x := by
  have he : L.casimir γ i j x = 0 := by
    rcases lt_or_gt_of_ne hij with hl|hl
    · rw [h.casimir_of_le (ha hl.le),Module.End.mul_apply,hk i j hl,map_zero]
    · rw [h.casimir_of_ge (ha hl.le) hx,hk j i hl,map_zero]
  simpa using L.exchange_apply γ i j 0 t x (by simp [he,level])

theorem highest_product (h : L.Rational) (ha : Antitone γ) (hx : x ∈ L.weight γ)
    (hk : ∀ i j, i < j → L.E i j x = 0)
    (w : List (Order.Crossing n)) (hw : ∀ c ∈ w, c.i ≠ c.j) :
    L.product γ w x = x := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [product,Module.End.mul_apply,highest_fixed h ha hx hk (hw c List.mem_cons_self)]
    exact ih (fun d hd ↦ hw d (List.mem_cons_of_mem c hd))

end Upq.Angular.Space
