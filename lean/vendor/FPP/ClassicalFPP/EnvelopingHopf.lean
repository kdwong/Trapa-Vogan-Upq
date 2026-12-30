import ClassicalFPP.EnvelopingCoproduct
import ClassicalFPP.LowestWeightCentralCharacter

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "T" => 𝕌 ⊗[ℂ] 𝕌
local notation "Δ" => envelopingCoproduct (g := g)
local notation "ε" => LieCochain.envelopingAugmentation (g := g)
local notation "S" => envelopingAntipode (g := g)
local notation "μ" => LinearMap.mul' ℂ 𝕌

private theorem antipode_one : S (1 : 𝕌) = 1 := by
  simpa only [map_one] using (envelopingAntipode_algebraMap (g := g) 1)

private def sandwich (s : 𝕌) : T →ₗ[ℂ] 𝕌 :=
  TensorProduct.lift ((LinearMap.mul ℂ 𝕌).compl₁₂ ((LinearMap.mul ℂ 𝕌).flip s) LinearMap.id)

private theorem sandwich_tmul (s a b : 𝕌) :
    sandwich s (a ⊗ₜ[ℂ] b) = a * s * b := rfl

private theorem sandwich_algebraMap (c : ℂ) :
    sandwich (g := g) (algebraMap ℂ 𝕌 c) = c • μ := by
  apply TensorProduct.ext'
  intro a b
  change a * algebraMap ℂ 𝕌 c * b = c • (a * b)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc]

private abbrev contractRight : T →ₗ[ℂ] 𝕌 := (μ).comp ((S).lTensor 𝕌)
private abbrev contractLeft : T →ₗ[ℂ] 𝕌 := (μ).comp ((S).rTensor 𝕌)

private theorem contractRight_tmul (a b : 𝕌) :
    contractRight (a ⊗ₜ[ℂ] b) = a * S b := rfl

private theorem contractLeft_tmul (a b : 𝕌) :
    contractLeft (a ⊗ₜ[ℂ] b) = S a * b := rfl

private theorem contractRight_mul (p q : T) :
    contractRight (p * q) = sandwich (contractRight q) ((S).lTensor 𝕌 p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | add p r hp hr => simp only [add_mul, map_add, hp, hr]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, sandwich_tmul]
    induction q using TensorProduct.induction_on with
    | zero => simp only [mul_zero, map_zero, zero_mul]
    | add q r hq hr => simp only [mul_add, map_add, hq, hr, add_mul]
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, contractRight_tmul, envelopingAntipode_mul, mul_assoc]

private theorem contractLeft_mul (p q : T) :
    contractLeft (p * q) = sandwich (contractLeft p) ((S).rTensor 𝕌 q) := by
  induction q using TensorProduct.induction_on with
  | zero => simp only [mul_zero, map_zero]
  | add q r hq hr => simp only [mul_add, map_add, hq, hr]
  | tmul c d =>
    rw [LinearMap.rTensor_tmul, sandwich_tmul]
    induction p using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero, mul_zero]
    | add p r hp hr => simp only [add_mul, map_add, hp, hr, mul_add]
    | tmul a b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, contractLeft_tmul, envelopingAntipode_mul, mul_assoc]

/-- Multiplying the coproduct after applying the antipode in the second factor
gives the scalar augmentation. -/
theorem envelopingCoproduct_antipodeRight (u : 𝕌) :
    μ ((S).lTensor 𝕌 (Δ u)) = algebraMap ℂ 𝕌 (ε u) := by
  change contractRight (Δ u) = _
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x =>
    simp only [envelopingCoproduct_ι, map_add, contractRight_tmul, antipode_one,
      envelopingAntipode_ι, one_mul, mul_one, add_neg_cancel, LieCochain.envelopingAugmentation_ι,
      map_zero]
  | algebraMap c =>
    rw [(Δ).commutes, (ε).commutes]
    change contractRight (algebraMap ℂ T c) = algebraMap ℂ 𝕌 c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.TensorProduct.one_def, contractRight_tmul, antipode_one, mul_one]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul u v hu hv =>
    have hΔ : Δ (u * v) = Δ u * Δ v := map_mul (Δ) u v
    rw [hΔ, contractRight_mul, hv, sandwich_algebraMap, LinearMap.smul_apply]
    change ε v • contractRight (Δ u) = _
    rw [hu, Algebra.smul_def, ← (algebraMap ℂ 𝕌).map_mul]
    exact congrArg (algebraMap ℂ 𝕌) ((mul_comm (ε v) (ε u)).trans (map_mul (ε) u v).symm)

/-- Multiplying the coproduct after applying the antipode in the first factor
gives the scalar augmentation. -/
theorem envelopingCoproduct_antipodeLeft (u : 𝕌) :
    μ ((S).rTensor 𝕌 (Δ u)) = algebraMap ℂ 𝕌 (ε u) := by
  change contractLeft (Δ u) = _
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x =>
    simp only [envelopingCoproduct_ι, map_add, contractLeft_tmul, antipode_one,
      envelopingAntipode_ι, one_mul, mul_one, neg_add_cancel, LieCochain.envelopingAugmentation_ι,
      map_zero]
  | algebraMap c =>
    rw [(Δ).commutes, (ε).commutes]
    change contractLeft (algebraMap ℂ T c) = algebraMap ℂ 𝕌 c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.TensorProduct.one_def, contractLeft_tmul, antipode_one, mul_one]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul u v hu hv =>
    have hΔ : Δ (u * v) = Δ u * Δ v := map_mul (Δ) u v
    rw [hΔ, contractLeft_mul, hu, sandwich_algebraMap, LinearMap.smul_apply]
    change ε u • contractLeft (Δ v) = _
    rw [hv, Algebra.smul_def, ← (algebraMap ℂ 𝕌).map_mul]
    exact congrArg (algebraMap ℂ 𝕌) (map_mul (ε) u v).symm

end ClassicalFPP

