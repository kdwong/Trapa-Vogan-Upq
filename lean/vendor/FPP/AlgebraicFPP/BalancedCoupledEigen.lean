import AlgebraicFPP.BalancedCoupled

/-! Right and left equations at a spectral value of the coupled matrix. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]
local notation "D" => ι → ℝ
local notation "V" => (ι → ℝ) × (ι → ℝ)

variable {x : ι → ℝ} {a s : ℝ}

theorem coupled_kernel {v : V} (hv : coupled x a v = s • v) :
    equation x a s v.1 = (-((s-a) * total v.1)) • (1 : D) ∧
    first x a v.1 = (s-a) • v.2 := by
  obtain ⟨d,t⟩ := v
  have h₁ : (1-a) • d - total d • (1 : D) + second x a t = s • d := congrArg Prod.fst hv
  have h₂ : first x a d + a • t = s • t := congrArg Prod.snd hv
  have he : first x a d = (s-a) • t := by rw [sub_smul,← h₂,add_sub_cancel_right]
  refine ⟨?_,he⟩
  change equation x a s d = _
  rw [equation_apply,step,LinearMap.comp_apply,he,map_smul]
  have h₃ : second x a t = s • d - ((1-a) • d - total d • (1 : D)) := by
    rw [← h₁,add_sub_cancel_left]
  change _ = (-((s-a) * total d)) • (1 : D)
  rw [h₃]
  module

/-- The source component of the left eigenvector satisfies the
transpose of the second-order equation. -/
theorem coupled_cokernel (R : (V) →ₗ[ℝ] ℝ)
    (hr : ∀ v, R (coupled x a v) = s * R v) :
    (∀ t : D, R (second x a t,0) = (s-a) * R (0,t)) ∧
    ∀ d : D, R (equation x a s d,0) = -((s-a) * total d) * R (1,0) := by
  have he (t : D) : R (second x a t,0) = (s-a) * R (0,t) := by
    have h := hr (0,t)
    have hk : coupled x a (0,t) = (second x a t,0) + a • ((0,t) : V) := by
      rw [coupled_apply,map_zero,map_zero]
      change _ = (second x a t + a • (0 : D),0 + a • t)
      simp
    rw [hk,map_add,map_smul,smul_eq_mul] at h
    linarith
  refine ⟨he,?_⟩
  intro d
  have h := hr (d,0)
  have hk : coupled x a (d,0) =
      (1-a) • ((d,0) : V) - total d • ((1,0) : V) + (0,first x a d) := by
    rw [coupled_apply,map_zero]
    apply Prod.ext <;> simp
  have hd : (equation x a s d,(0 : D)) =
      ((s-a)*(s+a-1)) • ((d,0) : V) - (second x a (first x a d),0) := by
    rw [equation_apply]
    apply Prod.ext <;> simp [step]
  rw [hk,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  rw [hd,map_sub,map_smul,smul_eq_mul,he]
  linear_combination -(s-a) * h

end BalancedTrace

end ClassicalFPP
