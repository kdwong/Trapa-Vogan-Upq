import Upq.SignPredicates

/-! # The final configuration in Sections 13, 14 and 18 -/

namespace Upq.Angular
open Multiset

/-- The endpoint conditions after deleting g rows in the first block. -/
structure Selection (D : Rows) (a b : ℤ) (g : ℕ) (R : Rows) : Prop where
  decomp : D = portion b a g + R
  length : b - 2*a + 2 ≤ (g : ℤ)
  stop : ∀ x ∈ R, x.γ = b → x.u < a + g

namespace SignPredicates
variable (S : SignPredicates)

/-- D is the middle list of (78), y is the last row and b is the
first angular weight in D. The two ends have already been oriented
by (106). The nonnegativity assertions are on the middle list. -/
structure Obstruction (m : ℕ) (D : Rows) (y : Row) (a b : ℤ) : Prop where
  size : m = D.card + 2
  last : Strict y.dual (dual D)
  first : AtMost b D
  radius : ∃ x ∈ D, x.γ = b ∧ b-a < x.u
  gap : 2*a < b
  orientation : a + y.u - 1 ≤ b
  positive : S.Positive D
  left : S.P D a
  right : S.Q D (1-y.u)
  tests : S.Tests (y ::ₘ D)
  auxiliary : S.E (y ::ₘ D) a
  failure : ¬ S.Mixed D a y.u 1

/-- The conclusions on the remaining middle list before shifting. -/
structure Remaining (R : Rows) (t w : ℤ) : Prop where
  positive : S.Positive R
  left : S.P R t
  right : S.Q R (1-w)

variable {S : SignPredicates} {m : ℕ} {D R : Rows} {a b : ℤ} {g : ℕ} {y : Row}

theorem Obstruction.bounds (h : S.Obstruction m D y a b) (sel : Selection D a b g R) :
    1 ≤ g ∧ y.u < a + g ∧ b+1 < 2*(a+g) ∧ b + 1 - a ≤ a + g ∧
    0 ≤ (b+1-a-y.u)*(a+g+1-y.u) := by
  have := sel.length
  have := h.orientation
  have := h.gap
  refine ⟨by omega, by omega, by omega, by omega, mul_nonneg (by omega) (by omega)⟩

end SignPredicates
end Upq.Angular
