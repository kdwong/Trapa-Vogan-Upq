import ClassicalFPP.ExteriorVolumeChain

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {g V : Type*} [AddCommGroup g] [Module ℂ g] [FiniteDimensional ℂ g]
  [AddCommGroup V] [Module ℂ V]

local instance absoluteVolumeChainsAddCommGroup (n : ℕ) :
    AddCommGroup (Chains g V n) := TensorProduct.addCommGroup

/-- A volume form identifies ordinary chains and cochains in complementary
degrees for an arbitrary complex coefficient space. -/
theorem volumeChainMap_bijective (Ω : ExteriorAlgebra ℂ g →ₗ[ℂ] ℂ) {j k : ℕ}
    (h : Module.finrank ℂ g = j + k)
    (hΩ : Ω.comp (⋀[ℂ]^(j + k) g).subtype ≠ 0) :
    Function.Bijective (volumeChainMap (U := V) Ω j k) := by
  classical
  let _ : FiniteDimensional ℂ (⋀[ℂ]^k g) :=
    Module.Finite.of_basis ((Module.finBasis ℂ g).exteriorPower k)
  let ω := Ω.comp (⋀[ℂ]^(j + k) g).subtype
  let e := TensorProduct.congr (exteriorVolumeDuality h ω hΩ) (LinearEquiv.refl ℂ V)
  let f := (e.trans (dualTensorHomEquiv ℂ (⋀[ℂ]^k g) V)).trans
    exteriorPower.alternatingMapLinearEquiv.symm
  have he : (volumeChainMap (U := V) Ω j k) = f.toLinearMap := by
    apply TensorProduct.ext'
    intro x v
    apply AlternatingMap.ext
    intro y
    rw [volumeChainMap_tmul, volumeCochain_apply]
    change _ = (dualTensorHomEquiv ℂ (⋀[ℂ]^k g) V (e (x ⊗ₜ[ℂ] v)))
      (exteriorPower.ιMulti ℂ k y)
    simp only [e, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    rfl
  rw [he]
  exact f.bijective

end ClassicalFPP.LieCochain
