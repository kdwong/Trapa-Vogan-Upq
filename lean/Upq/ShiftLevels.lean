import Upq.ShiftString

/-! # The two Casimir eigenvectors -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n m : ℕ} {L : Space n} {γ : Weight n} {i j : Fin n} {x : L.V} {t : ℝ}
variable (hij : i ≠ j) (ha : γ j ≤ γ i) (hl : L.Rational) (hx : L.String γ i j (m+1) x)
include hij ha hl hx

theorem shift_high (t : ℝ) :
    let w := ((diff γ i j:ℂ)+m+2) • L.insertAt i x + L.insertAt j (L.E i j x)
    L.defining.exchange (γ+box i) i j t w =
      (scalar (diff γ i j+1) (m+1) t : ℂ) • w := by
  intro w
  rw [← (shift_gap hij ha).2]
  apply exchange_apply
  unfold w
  rw [map_add,map_smul,shift_casimir_first hij ha hl hx,shift_casimir_second hij ha hl hx,
    (shift_gap hij ha).2]
  unfold level
  push_cast
  module

theorem shift_low (t : ℝ) :
    let w := ((m:ℂ)+1) • L.insertAt i x - L.insertAt j (L.E i j x)
    L.defining.exchange (γ+box i) i j t w = (scalar (diff γ i j+1) m t : ℂ) • w := by
  intro w
  rw [← (shift_gap hij ha).2]
  apply exchange_apply
  unfold w
  rw [map_sub,map_smul,shift_casimir_first hij ha hl hx,shift_casimir_second hij ha hl hx,
    (shift_gap hij ha).2]
  unfold level
  push_cast
  module

end Upq.Angular.Space
