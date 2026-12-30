import Upq.Portion

/-! # Existence of a chain for every starting point -/

namespace Upq.Angular
open Multiset
variable {D D' : Rows} {r : ℕ} {a : ℤ}

theorem first_row (h : D ≠ 0) : ∃ x ∈ D, AtMost x.γ D :=
  exists_max_image Row.γ h

theorem chain_exists (D : Rows) (a : ℤ) : ∃ D' r, Chain D a D' r := by
  induction D using Multiset.strongInductionOn generalizing a with
  | _ D ih =>
    by_cases hd : D = 0
    · subst D
      exact ⟨0,0,Chain.nil a⟩
    obtain ⟨x,hx,hb⟩ := first_row hd
    by_cases hy : slot x.γ a ∈ D
    · obtain ⟨R,rfl⟩ := exists_cons_of_mem hy
      obtain ⟨R',r,hr⟩ := ih R (lt_cons_self _ _) (a+1)
      exact ⟨_,_,Chain.take (atMost_cons.mp hb).2 hr⟩
    · obtain ⟨R,rfl⟩ := exists_cons_of_mem hx
      obtain ⟨R',r,hr⟩ := ih R (lt_cons_self _ _) a
      exact ⟨_,_,Chain.pass (atMost_cons.mp hb).2 hy hr⟩

theorem Chain.bounds (h : Chain D a D' r) : r ≤ D.card ∧ D'.card = D.card := by
  induction h with
  | nil => simp
  | take _ _ ih => simp only [card_cons]; omega
  | pass _ _ _ ih => simp only [card_cons]; omega

end Upq.Angular
