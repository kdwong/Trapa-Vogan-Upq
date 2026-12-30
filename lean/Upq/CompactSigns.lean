import Upq.Triangles
import Upq.Adjoining

/-! # Compact forms in Sections 5–7

The argument of the polynomial is measured from the common lattice
origin. The tests refer to the entire weight space, before taking
the quotient by the radical of the opposition form. -/

noncomputable section
open scoped InnerProductSpace
namespace Upq.Angular
namespace Order
variable {n : ℕ} (A : Order n) (L : Space n)

/-- Nonnegativity of the full multiplicity form in (30). -/
def Nonnegative : Prop := ∀ x ∈ L.weight A.γ, 0 ≤ (⟪A.H L x,x⟫_ℂ).re

/-- Nonnegativity of the pullback of the polynomial form in Section 6. -/
def PolyNonnegative (a : ℝ) : Prop :=
  ∀ x ∈ L.defining.weight A.γ, 0 ≤ (⟪A.H L.defining (A.P L a x),x⟫_ℂ).re

def Regular (a : ℝ) : Prop :=
  ∀ x ∈ L.defining.weight A.γ, A.H L.defining (A.P L a x) = 0 → A.H L.defining x = 0

end Order

namespace Opposition

def positive (D : Rows) : Prop :=
  ∀ {n : ℕ} (A : Order n), A.Presents D → ∀ L : Space n, L.Rational → A.Nonnegative L

def tests (D : Rows) : Prop :=
  ∀ {n : ℕ} (A : Order n), A.Presents D → ∀ δ, First A.γ δ →
    ∀ L : Space n, L.Simple δ → A.Nonnegative L

def polynomial (D : Rows) (a : ℤ) : Prop :=
  ∀ {n : ℕ} (A : Order n), A.Presents D → ∀ L : Space n, L.Rational → A.PolyNonnegative L a

def auxiliary (D : Rows) (a : ℤ) : Prop :=
  ∀ {n : ℕ} (A : Order n), A.Presents D → ∀ δ, Subtract A.γ δ →
    ∀ L : Space n, L.Simple δ → A.PolyNonnegative L a

def regularAbove (D : Rows) (t : ℤ) : Prop :=
  ∀ {n : ℕ} (A : Order n), A.Presents D → ∀ L : Space n, L.Rational →
    ∀ z : ℝ, t < z → A.Regular L z

/-- The mixed form enters only in Sections 14 and 16. -/
def signs (mixed : Rows → ℤ → ℤ → ℕ → Prop) : SignPredicates :=
  ⟨tests,positive,auxiliary,polynomial,regularAbove,mixed⟩

theorem positive_tests {D : Rows} (hp : positive D) : tests D :=
  fun A ha _ _ L hL ↦ hp A ha L hL.rational

theorem restrict_polynomial {D : Rows} {a : ℤ} (hp : polynomial D a) : auxiliary D a :=
  fun A ha _ _ L hL ↦ hp A ha L hL.rational

theorem empty_positive : positive 0 := by
  intro n A ha L _ x _
  have hn := A.card _ ha
  simp only [Multiset.card_zero] at hn
  subst n
  have hw : A.word = [] := by simp [Order.word]
  rw [Order.H,hw,Order.operator,Module.End.one_apply]
  exact inner_self_nonneg (𝕜 := ℂ) (x := x)

theorem empty_polynomial (a : ℤ) : polynomial 0 a := by
  intro n A ha L _ x _
  have hn := A.card _ ha
  simp only [Multiset.card_zero] at hn
  subst n
  have hx : x = 0 := L.bundle_ext (fun i ↦ Fin.elim0 i)
  rw [hx,inner_zero_right,Complex.zero_re]

theorem vacuous {mixed} : (signs mixed).Vacuous :=
  ⟨empty_positive,empty_polynomial⟩

end Opposition
end Upq.Angular
