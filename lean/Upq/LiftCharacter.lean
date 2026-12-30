import Upq.Statement
import Mathlib.Tactic.Ring

/-! # The lattice of the infinitesimal character in (18) -/

noncomputable section
namespace Upq

variable {n m : ℕ}

theorem shifted_iff {Λ : Fin n → ℝ} :
    ShiftedIntegral Λ ↔ ∀ i, ∃ a : ℤ, Λ i = rho n i + a := by
  constructor
  · rintro ⟨σ,z,hz⟩ i
    refine ⟨z (σ.symm i) + i.val - (σ.symm i).val, ?_⟩
    have h := hz (σ.symm i)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    simp only [rho, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    ring
  · intro h
    choose z hz using h
    exact ⟨Equiv.refl _,z,hz⟩

/-- The affine inclusion of Cartan parameters in (18). Here ℓ is the
scalar twist a+s on the original matrix algebra. -/
def liftCharacter (m q : ℕ) (ℓ : ℤ) (Λ : Fin n → ℝ) (i : Fin m) : ℝ :=
  if h : i.val < n then Λ ⟨i.val,h⟩ + ((m : ℝ) - n) / 2 + q - ℓ
  else q + rho m i

theorem liftCharacter_integral (m q : ℕ) (ℓ : ℤ) {Λ : Fin n → ℝ}
    (h : ShiftedIntegral Λ) : ShiftedIntegral (liftCharacter m q ℓ Λ) := by
  apply shifted_iff.mpr
  intro i
  unfold liftCharacter
  split
  · rename_i hi
    obtain ⟨z,hz⟩ := shifted_iff.mp h ⟨i.val,hi⟩
    refine ⟨z + q - ℓ, ?_⟩
    rw [hz]
    simp only [rho, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    ring
  · exact ⟨q, by rw [Int.cast_natCast, add_comm]⟩

/-- The two parameters of every ordinary polynomial Cauchy summand. -/
theorem liftCharacter_cauchy (m q : ℕ) (ℓ : ℤ) (σ : Fin n → ℝ) (i : Fin m) :
    liftCharacter m q ℓ (fun j ↦ σ j + ℓ + rho n j) i =
    (if h : i.val < n then σ ⟨i.val,h⟩ else 0) + q + rho m i := by
  simp only [liftCharacter, rho]
  split <;> ring

end Upq
