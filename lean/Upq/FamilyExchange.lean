import Upq.PositionOn

/-! # The two signs in the exchange of auxiliary positions -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {A : Order n} {L : Space n} {D : Rows} {a : ℤ} {ε : ℝ}
namespace Order
open Hermitian
variable (hl : L.Rational) {i j k : Fin (d+1)}

theorem sign_factor (a : ℤ) (he : ε = 1 ∨ ε = -1) (s t : ℝ) :
    (ε:ℂ) * (((a+ε*s:ℝ):ℂ) - ((a+ε*t:ℝ):ℂ)) = ((s-t:ℝ):ℂ) := by
  rcases he with rfl|rfl <;> push_cast <;> ring

theorem family_exchange (ha : A.Presents D) (a : ℤ) (he : ε = 1 ∨ ε = -1) (hne : i ≠ j)
    (s t : ℝ) (x : (L.power (d+1)).weight A.γ) :
    numerical (L.signedSwap A.γ ε i j) (s-t) (A.family hl a ε i s (A.family hl a ε j t x)) =
    A.family hl a ε j t (A.family hl a ε i s (numerical (L.signedSwap A.γ ε i j) (s-t) x)) := by
  have e := congrArg (fun v : (L.power (d+1)).V ↦ (ε:ℂ) • v)
    (position_exchange ha hl hne (a+ε*s) (a+ε*t) x.property)
  simp only [smul_add,smul_smul,sign_factor a he] at e
  rw [numerical_apply,numerical_apply,map_add,map_smul,map_add,map_smul]
  apply Subtype.ext
  rw [← map_smul (A.position L j (a+ε*t)) (ε:ℂ),
    ← map_smul (A.position L i (a+ε*s)) (ε:ℂ)] at e
  exact e

end Order
end Upq.Angular
