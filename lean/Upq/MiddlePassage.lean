import Upq.MiddleWord
import Upq.OmitAt
import Upq.LargeInverse
import Upq.ExchangeSymmetry

/-! # The product and its inverse along a marked interval -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Angular.Order
variable {n : ℕ} {A : Order n} {x : Row} {j k : Fin (n+1)}
namespace Space
variable {M : Space (n+1)} {η : Weight (n+1)} {t : Fin n → ℝ}

def along (M : Space (n+1)) (η : Weight (n+1)) (j : Fin (n+1)) (t : Fin n → ℝ)
    (l : List (Fin n)) := M.product η (l.map (markedFactor j t))

theorem along_cons (i : Fin n) (l : List (Fin n)) :
    M.along η j t (i::l) = M.along η j t l * M.exchange η j (j.succAbove i) (t i) := rfl

theorem along_append (l r : List (Fin n)) :
    M.along η j t (l++r) = M.along η j t r * M.along η j t l := by
  rw [along,List.map_append,product_append]
  rfl

theorem along_weight (hm : M.Rational) (t : Fin n → ℝ) (l : List (Fin n)) {v : M.V}
    (hv : v ∈ M.weight η) : M.along η j t l v ∈ M.weight η := by
  induction l generalizing v with
  | nil => exact hv
  | cons i l ih => exact ih (hm.exchange_stable _ _ _ hv)

theorem along_pair (l : List (Fin n)) (v w : M.V) :
    ⟪M.along η j t l v,w⟫_ℂ = ⟪v,M.along η j t l.reverse w⟫_ℂ := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [along_cons,Module.End.mul_apply,ih,exchange_symmetric,List.reverse_cons,
      along_append,Module.End.mul_apply]
    rfl

theorem small_inverse (hm : M.Rational) {i : Fin (n+1)} (hi : j ≠ i)
    {s : ℝ} (hs : s ≤ 0) (ht : 0 < s + (1+(diff η j i:ℝ)/2))
    {v : M.V} (hv : v ∈ M.weight η) :
    M.exchange η j i (-s) (M.exchange η j i s v) = v := by
  obtain ⟨w,hw,h⟩ := hm.strings hi hv
  rw [← hw,map_sum,map_sum]
  apply sum_congr rfl
  intro a _
  obtain ⟨m,h₁⟩ := h a
  have he := scalar_inverse (diff η j i) m (x := s) (by
    intro b _
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b,Nat.cast_nonneg (α := ℝ) (diff η j i)])
  rw [h₁.exchange,map_smul,h₁.exchange,smul_smul,← Complex.ofReal_mul,he,
    Complex.ofReal_one,one_smul]

theorem along_inverse (hm : M.Rational) {l : List (Fin n)}
    (hs : ∀ i ∈ l, t i ≤ 0)
    (ht : ∀ i, 0 < t i + (1+(diff η j (j.succAbove i):ℝ)/2))
    {v : M.V} (hv : v ∈ M.weight η) :
    M.along η j (-t) l.reverse (M.along η j t l v) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [along_cons,List.reverse_cons,along_append,Module.End.mul_apply,Module.End.mul_apply,
      ih (fun a ha ↦ hs a (List.mem_cons_of_mem i ha)) (hm.exchange_stable _ _ _ hv)]
    exact small_inverse hm (j.succAbove_ne i).symm (hs i List.mem_cons_self) (ht i) hv

end Space

theorem Order.product_old_at (A : Order n) (x : Row) (j k : Fin (n+1)) (M : Space (n+1))
    (w : List (Crossing n)) :
    M.product (A.adjoinAt x j k).γ (w.map (Crossing.through j.succAbove)) =
      (M.omitAt j).product A.γ w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.map_cons,Space.product,Space.product,ih]
    simp only [Crossing.through,Space.exchange,Space.raise,Space.diff,γ,adjoin_old]
    rfl

end Upq.Angular
