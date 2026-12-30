import Upq.Angular

/-! # Logical form of the compact signature criterion

The proof by least length uses the following predicates on lists.
They carry no hypotheses. In the application the first two predicates
refer to the opposition form, the next two to P, the fifth to regularity
of its inverse, and the last to the mixed form of Sections 14 and 16. -/

namespace Upq.Angular

structure SignPredicates where
  Tests : Rows → Prop
  Positive : Rows → Prop
  E : Rows → ℤ → Prop
  P : Rows → ℤ → Prop
  RegularAbove : Rows → ℤ → Prop
  Mixed : Rows → ℤ → ℤ → ℕ → Prop

namespace SignPredicates

variable (S : SignPredicates)

def Q (D : Rows) : ℤ → Prop := S.P (dual D)

def Fails (D : Rows) : Prop := S.Tests D ∧ ¬ S.Positive D

def Smaller (m : ℕ) : Prop := ∀ D : Rows, D.card < m → S.Tests D → S.Positive D

def Criterion : Prop := ∀ D : Rows, S.Tests D → S.Positive D

theorem of_least (h : ∀ D : Rows, S.Smaller D.card → S.Fails D → False) : S.Criterion := by
  classical
  intro D hd
  by_contra hn
  let R (n : ℕ) := ∃ L : Rows, L.card = n ∧ S.Fails L
  have he : ∃ n, R n := ⟨D.card,D,rfl,hd,hn⟩
  obtain ⟨L,hl,hf⟩ := Nat.find_spec he
  apply h L _ hf
  intro K hk ht
  by_contra hneg
  exact (hk.trans_eq hl).not_ge (Nat.find_min' he (m := K.card) ⟨K,rfl,ht,hneg⟩)

end SignPredicates
end Upq.Angular
