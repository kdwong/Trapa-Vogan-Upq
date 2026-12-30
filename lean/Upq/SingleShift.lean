import Upq.Chain

/-! # A chain consisting of a single selected row -/

namespace Upq.Angular
open Multiset
variable {D : Rows} {x y : Row} {a b : ℤ}

theorem slot_bounds (b a : ℤ) : (slot b a).v ≤ a ∧ a ≤ (slot b a).u :=
  ⟨min_le_left _ _,le_max_left _ _⟩

theorem Chain.none (h : ∀ b, slot b a ∉ D) : Chain D a D D.card := by
  induction D using Multiset.strongInductionOn with
  | _ D ih =>
    by_cases hd : D = 0
    · subst D
      exact Chain.nil _
    obtain ⟨y,hy,ht⟩ := first_row hd
    obtain ⟨R,rfl⟩ := exists_cons_of_mem hy
    rw [card_cons]
    exact Chain.pass (atMost_cons.mp ht).2 (h _) (ih R (lt_cons_self _ _)
      (fun c hc ↦ h c (mem_cons_of_mem hc)))

theorem Chain.single (hb : ∀ c, slot c a ∈ D → c ≤ b)
    (ha : ∀ c, slot c (a+1) ∈ D → b < c) :
    Chain (slot b a ::ₘ D) a (slot (b+1) (a+1) ::ₘ D) D.card := by
  induction D using Multiset.strongInductionOn with
  | _ D ih =>
    by_cases h : AtMost b D
    · apply Chain.take h
      apply Chain.none
      intro c hc
      exact (ha c hc).not_ge (by simpa using h _ hc)
    unfold AtMost at h
    push Not at h
    obtain ⟨y,hy,hgt⟩ := h
    obtain ⟨z,hz,ht⟩ := first_row (card_pos.mp (card_pos_iff_exists_mem.mpr ⟨y,hy⟩))
    have hl := hgt.trans_le (ht y hy)
    have hn : slot z.γ a ∉ slot b a ::ₘ D := by
      intro hm
      rcases mem_cons.mp hm with he|he
      · exact hl.ne (by simpa using congrArg Row.γ he.symm)
      · exact hl.not_ge (hb _ he)
    obtain ⟨R,rfl⟩ := exists_cons_of_mem hz
    rw [cons_swap,cons_swap (slot (b+1) _),card_cons]
    rw [cons_swap] at hn
    apply Chain.pass (atMost_cons.mpr ⟨by simpa using hl.le,(atMost_cons.mp ht).2⟩) hn
    exact ih R (lt_cons_self _ _) (fun _ h ↦ hb _ (mem_cons_of_mem h))
      (fun _ h ↦ ha _ (mem_cons_of_mem h))

end Upq.Angular
