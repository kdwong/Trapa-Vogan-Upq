import Upq.Translation
import Upq.LiftCharacter

/-! # Locating the endpoints in the translated lattice -/

noncomputable section
namespace Upq.Angular
variable {n p d : ℕ}

theorem coordinate_integral (hp : p = n+d) {Λ : Fin (p+n) → ℝ}
    (h : ShiftedIntegral Λ) (i) :
    ∃ u : ℤ, Λ i = (u : ℝ) + ((d : ℝ)+1)/2 := by
  obtain ⟨z,hz⟩ := shifted_iff.mp h i
  refine ⟨z + n - 1 - i.val,?_⟩
  subst p
  rw [hz,rho]
  push_cast
  ring

theorem rows_of_character (hp : p = n+d) {Λ : Fin (p+n) → ℝ}
    (h : ShiftedIntegral Λ) (γ : Weight n) (ν : Fin n → ℝ) (hn : ∀ i, 0 ≤ ν i)
    (hu : ∀ i, ∃ j, Λ j = (γ i : ℝ)/2 + ν i)
    (hv : ∀ i, ∃ j, Λ j = (γ i : ℝ)/2 - ν i) :
    ∃ f : Fin n → Row, ∀ i, (f i).character (d+1) = (γ i,ν i) := by
  apply Classical.axiomOfChoice (β := fun _ : Fin n ↦ Row)
    (r := fun i x ↦ x.character (d+1) = (γ i,ν i))
  intro i
  obtain ⟨j,hj⟩ := hu i
  obtain ⟨k,hk⟩ := hv i
  obtain ⟨u,hu'⟩ := coordinate_integral hp h j
  obtain ⟨v,hv'⟩ := coordinate_integral hp h k
  have hle : (v : ℝ) ≤ (u : ℝ) := by linarith [hn i]
  have he : (u : ℝ) + v + (d+1) = γ i := by linarith
  refine ⟨⟨u,v,Int.cast_le.mp hle⟩,Prod.ext ?_ ?_⟩
  · change u + v + (d+1 : ℤ) = γ i
    exact_mod_cast he
  · change ((↑(u-v) : ℝ)/2) = ν i
    rw [Int.cast_sub]
    linarith

end Upq.Angular
