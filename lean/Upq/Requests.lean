import Upq.EndpointCounts

/-! # Distinct rows for a consecutive set of endpoints -/

namespace Upq.Angular
open Multiset
variable {a b t : ℤ} {g : ℕ} {x : Row} {D : Rows}

theorem slot_eq (h : x.γ = b) : x = slot b t ↔ x.u = t ∨ x.v = t := by
  constructor
  · rintro rfl
    simp only [slot,pair]
    omega
  · rintro (rfl|rfl)
    · exact (slot_of_γ h).symm
    · have he : x.v = b-x.u := by unfold Row.γ at h; omega
      rw [he,slot_comm,slot_of_γ h]

def hit (a : ℤ) (g : ℕ) (u : ℤ) : ℕ := if a ≤ u ∧ u < a+g then 1 else 0

theorem hit_step (a u : ℤ) (g : ℕ) :
    hit a (g+1) u = hit (a+1) g u + if u = a then 1 else 0 := by
  unfold hit
  split_ifs <;> omega

/-- A row is requested once for each distinct endpoint in the interval. -/
theorem count_portion (h : x.γ = b) (a : ℤ) (g : ℕ) :
    count x (portion b a g) = hit a g x.u + if x.u = x.v then 0 else hit a g x.v := by
  induction g generalizing a with
  | zero => simp [portion,hit]; split_ifs <;> omega
  | succ g ih =>
    rw [portion,count_cons,ih,hit_step,hit_step]
    simp only [slot_eq h]
    by_cases he : x.u = x.v
    · simp [he]
    · simp only [he,if_false]
      split_ifs <;> omega

theorem portion_succ (b a : ℤ) (g : ℕ) :
    portion b a (g+1) = slot b (a+g) ::ₘ portion b a g := by
  rw [portion_split,portion,portion,add_cons,add_zero]

theorem slot_upper (h : b ≤ 2*t) : (slot b t).u = t := by
  simp only [slot,pair]
  omega

theorem count_portion_le (g : ℕ) (hg : (g : ℤ) = b-2*a+2)
    (hx : x ∈ portion b a g) :
    x.u ≤ b-a+1 ∧ count x (portion b a g) ≤
      if x.u = b-a+1 ∨ x.u = x.v then 1 else 2 := by
  have he := portion_uniform b a g x hx
  have hu := portion_upper b a g x hx
  refine ⟨by omega,?_⟩
  rw [count_portion he]
  unfold Row.γ at he
  unfold hit
  split_ifs <;> omega

theorem maximal_portion (h : portion b a g ≤ D) :
    ∃ k ≥ g, ∃ R, D = portion b a k + R ∧ slot b (a+k) ∉ R := by
  classical
  let f (j : ℕ) := portion b a j ≤ D
  have bound {j : ℕ} (hj : f j) : j ≤ D.card := (portion_card b a j) ▸ card_le_card hj
  let k := Nat.findGreatest f D.card
  have hk : f k := Nat.findGreatest_spec (bound h) h
  obtain ⟨R,hr⟩ := Multiset.le_iff_exists_add.mp hk
  refine ⟨k,Nat.le_findGreatest (bound h) h,R,hr,?_⟩
  intro he
  have hs : f (k+1) := by
    unfold f
    rw [portion_succ,hr,← singleton_add,add_comm]
    exact Multiset.add_le_add_left (singleton_le.mpr he)
  exact (Nat.lt_succ_self k).not_ge (Nat.le_findGreatest (bound hs) hs)

end Upq.Angular
