import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

noncomputable section

open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A complex sesquilinear form is determined by its diagonal, without a symmetry assumption. -/
theorem sesquilinear_eq_zero_of_diagonal (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ v, b v v = 0) : b = 0 := by
  ext v w
  change b v w = 0
  have h₁ := hb (v + w)
  have h₂ := hb (v + Complex.I • w)
  have hI : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
    hI, RingHom.id_apply, hb,
    smul_eq_mul, mul_zero, zero_add, add_zero] at h₁ h₂
  linear_combination (1 / 2 : ℂ) * h₁ - (Complex.I / 2) * h₂ +
    ((b v w - b w v) / 2) * Complex.I_sq

def leftTensorForm (b : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ) (w : W) :
    V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  (b.compl₂ ((TensorProduct.mk ℂ V W).flip w)).comp ((TensorProduct.mk ℂ V W).flip w)

def rightTensorForm (b : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ) (v : V) :
    W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ :=
  (b.compl₂ (TensorProduct.mk ℂ V W v)).comp (TensorProduct.mk ℂ V W v)

theorem leftTensorForm_symm (b : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (w : W) : (leftTensorForm b w).IsSymm :=
  ⟨fun v v' => hb.eq (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w)⟩

theorem rightTensorForm_symm (b : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (v : V) : (rightTensorForm b v).IsSymm :=
  ⟨fun w w' => hb.eq (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w')⟩

/-- A nonzero sesquilinear form on an algebraic tensor product is nonzero on the
diagonal of some pure tensor. Neither factor is required to be finite-dimensional. -/
theorem exists_pureTensor_diagonal_ne_zero
    (b : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ) (hb : b ≠ 0) :
    ∃ v w, b (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w) ≠ 0 := by
  by_contra! h
  have hl (w : W) : leftTensorForm b w = 0 :=
    sesquilinear_eq_zero_of_diagonal _ (fun v => h v w)
  have hr (v v' : V) :
      (b.compl₂ (TensorProduct.mk ℂ V W v')).comp (TensorProduct.mk ℂ V W v) = 0 := by
    apply sesquilinear_eq_zero_of_diagonal
    intro w
    exact congrArg (fun f : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ => f v v') (hl w)
  apply hb
  apply TensorProduct.ext'
  intro v w
  apply TensorProduct.ext'
  intro v' w'
  exact congrArg (fun f : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ => f w w') (hr v v')

/-- Proportionality of the first-factor restrictions gives the full tensor-product formula. -/
theorem sesquilinear_tensor_factorization
    (b : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ)
    (a : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v₀ : V) (hv₀ : a v₀ v₀ ≠ 0)
    (ha : ∀ w, ∃ c : ℂ, leftTensorForm b w = c • a) :
    ∀ v v' w w', b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
      a v v' * ((a v₀ v₀)⁻¹ * b (v₀ ⊗ₜ[ℂ] w) (v₀ ⊗ₜ[ℂ] w')) := by
  intro v v' w w'
  let q := (a v₀ v₀)⁻¹ • rightTensorForm b v₀
  have hz : (b.compl₂ (TensorProduct.mk ℂ V W v')).comp (TensorProduct.mk ℂ V W v) -
      a v v' • q = 0 := by
    apply sesquilinear_eq_zero_of_diagonal
    intro z
    obtain ⟨c, hc⟩ := ha z
    have h₁ := congrArg (fun f : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ => f v v') hc
    have h₀ := congrArg (fun f : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ => f v₀ v₀) hc
    change b (v ⊗ₜ[ℂ] z) (v' ⊗ₜ[ℂ] z) = c * a v v' at h₁
    change b (v₀ ⊗ₜ[ℂ] z) (v₀ ⊗ₜ[ℂ] z) = c * a v₀ v₀ at h₀
    change b (v ⊗ₜ[ℂ] z) (v' ⊗ₜ[ℂ] z) -
      a v v' * ((a v₀ v₀)⁻¹ * b (v₀ ⊗ₜ[ℂ] z) (v₀ ⊗ₜ[ℂ] z)) = 0
    rw [h₁, h₀]
    field_simp [hv₀]
    ring
  have h := congrArg (fun f : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ => f w w') hz
  change b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') -
    a v v' * ((a v₀ v₀)⁻¹ * b (v₀ ⊗ₜ[ℂ] w) (v₀ ⊗ₜ[ℂ] w')) = 0 at h
  exact sub_eq_zero.mp h

end ClassicalFPP
