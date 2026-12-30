import ClassicalFPP.TensorEnvelopingCentralPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g F I J : Type*} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup F] [Module ℂ F] [Fintype I]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "E" => Module.End ℂ F

private theorem tensor_piLeft_tmul
    {M : Type*} [AddCommGroup M] [Module ℂ M] [DecidableEq I]
    (f : I → M) (u : U) (i : I) :
    TensorProduct.piLeft ℂ U (fun _ : I ↦ M) (f ⊗ₜ[ℂ] u) i = f i ⊗ₜ[ℂ] u := by
  change TensorProduct.comm ℂ U M
    (TensorProduct.piRight ℂ ℂ U (fun _ : I ↦ M)
      (TensorProduct.comm ℂ (I → M) U (f ⊗ₜ[ℂ] u)) i) = _
  rw [TensorProduct.comm_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
    TensorProduct.comm_tmul]

/-- A family of representations that separates enveloping elements also
separates elements of the universal tensor action algebra. -/
theorem tensorEnvelopingSpecialization_family_separates
    (B : Module.Basis I ℂ F)
    {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (σ : ∀ j, g →ₗ⁅ℂ⁆ Module.End ℂ (V j))
    (hsep : ∀ u : U, (∀ j, lift ℂ (σ j) u = 0) → u = 0)
    (a : E ⊗[ℂ] U) (ha : ∀ j, tensorEnvelopingSpecialization (σ j) a = 0) :
    a = 0 := by
  classical
  let row : ((I → ℂ) ⊗[ℂ] U) ≃ₗ[ℂ] (I → U) :=
    (TensorProduct.piLeft ℂ U (fun _ : I ↦ ℂ)).trans
      (LinearEquiv.piCongrRight fun _ : I ↦ TensorProduct.lid ℂ U)
  let matrix : E ≃ₗ[ℂ] (I → I → ℂ) :=
    (LinearMap.toMatrix B B).trans (Matrix.ofLinearEquiv ℂ).symm
  let coeff : E ⊗[ℂ] U ≃ₗ[ℂ] (I → I → U) :=
    (TensorProduct.congr matrix (LinearEquiv.refl ℂ U)).trans
      ((TensorProduct.piLeft ℂ U (fun _ : I ↦ I → ℂ)).trans
        (LinearEquiv.piCongrRight fun _ : I ↦ row))
  have htmul (e : E) (u : U) (i k : I) :
      coeff (e ⊗ₜ[ℂ] u) i k = B.coord i (e (B k)) • u := by
    change TensorProduct.lid ℂ U
      (TensorProduct.piLeft ℂ U (fun _ : I ↦ ℂ)
        (TensorProduct.piLeft ℂ U (fun _ : I ↦ I → ℂ)
          (TensorProduct.congr matrix (LinearEquiv.refl ℂ U)
            (e ⊗ₜ[ℂ] u)) i) k) = _
    rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, tensor_piLeft_tmul,
      tensor_piLeft_tmul, TensorProduct.lid_tmul]
    change ((LinearMap.toMatrix B B e) i k) • u = _
    rw [LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  have hentry (j : J) (i k : I) (v : V j) :
      lift ℂ (σ j) (coeff a i k) v =
        TensorProduct.lid ℂ (V j) ((B.coord i).rTensor (V j)
          (tensorEnvelopingSpecialization (σ j) a (B k ⊗ₜ[ℂ] v))) := by
    clear ha
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul e u => simp [htmul]
    | add x y hx hy => simp [hx, hy]
  apply coeff.injective
  ext i k
  change coeff a i k = 0
  apply hsep
  intro j
  apply LinearMap.ext
  intro v
  rw [hentry j i k v, ha j]
  simp

end ClassicalFPP

