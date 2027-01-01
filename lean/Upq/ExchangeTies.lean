import Upq.ExchangeIntertwiner
import Upq.TiedOrders

/-! # Adjacent transpositions on a wall of the positive chamber -/

noncomputable section
open ClassicalFPP Equiv Module
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Transposition Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M N : Representations.{0} G.pair}
  {γ : Weight n} {ν : Fin n → ℝ} {σ τ : Perm (Fin n)} {i j : Fin n}
open CategoryTheory Representations
namespace Angular.Transposition


theorem Adjacent.swap (σ : Perm (Fin n)) (i j : Fin n) (h : i.val+1 = j.val) :
    Adjacent σ (σ * Equiv.swap i j) (σ i) (σ j) := by
  have hs (k) : (σ * Equiv.swap i j).symm k = Equiv.swap i j (σ.symm k) := by
    rw [Equiv.symm_apply_eq,Equiv.Perm.mul_apply]
    simp
  refine ⟨by simpa using h,by simp [hs],by simp [hs],?_⟩
  intro k hi hj
  have h₁ : σ.symm k ≠ i := fun e ↦ hi (σ.symm_apply_eq.mp e)
  have h₂ : σ.symm k ≠ j := fun e ↦ hj (σ.symm_apply_eq.mp e)
  rw [hs,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

end Angular.Transposition

/-- All decreasing orders of the real parameters can be realized on
the original module by replacing the evaluation functional. -/
theorem UnitaryPair.Flag.reorder (F : G.Flag M γ ν σ)
    (hσ : Antitone (ν ∘ σ)) (hτ : Antitone (ν ∘ τ)) :
    Nonempty (G.Flag M γ ν τ) := by
  apply ties_induction (P := fun ρ ↦ Nonempty (G.Flag M γ ν ρ)) hσ hτ ⟨F⟩
  rintro ρ ⟨B⟩ i j h he
  exact adjacent_equal B (Adjacent.swap ρ i j h) he

end Upq
end
