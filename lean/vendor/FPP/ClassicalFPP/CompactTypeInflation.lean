import ClassicalFPP.InjectiveCorestriction
import ClassicalFPP.RationalFirstLevel
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

variable {A₁ A₂ U : Type*} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [AddCommGroup U] [Module ℂ U]

/-- Inflation along an injective coordinate map preserves rational compact types. -/
def corestrictCompactType
    (φ : (ℂ ⊗[ℝ] A₁) →ₗc[ℂ] (ℂ ⊗[ℝ] A₂)) (hφ : Function.Injective φ)
    (τ : CompactType A₁) : CompactType A₂ where
  dim := τ.dim
  action := corestrictRationalComodule φ τ.action
  simple := by
    let _ := τ.action
    let _ := corestrictRationalComodule φ τ.action
    let E := corestrictSubcomoduleOrderIso φ hφ τ.action
    refine ⟨τ.simple.1, fun S => ?_⟩
    rcases τ.simple.2 (E.symm S) with h | h
    · left
      simpa only [E.apply_symm_apply, E.map_bot] using congrArg E h
    · right
      simpa only [E.apply_symm_apply, E.map_top] using congrArg E h

/-- Inflation preserves and reflects occurrence of each inflated rational compact type. -/
theorem compactType_occurs_corestrict_iff
    (φ : (ℂ ⊗[ℝ] A₁) →ₗc[ℂ] (ℂ ⊗[ℝ] A₂)) (hφ : Function.Injective φ)
    (τ : CompactType A₁) (c : RationalRepresentation A₁ U) :
    (corestrictCompactType φ hφ τ).Occurs (corestrictRationalComodule φ c) ↔ τ.Occurs c := by
  let _ := τ.action
  let _ := c
  let _ := corestrictRationalComodule φ τ.action
  let _ := corestrictRationalComodule φ c
  let E := corestrictHomEquiv_of_injective φ hφ τ.action c
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨E.symm f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨E f, hf⟩

/-- The full rational isotypic subspace is unchanged by inflation along
an injective coordinate map. -/
theorem compactType_isotypic_corestrict_eq
    (φ : (ℂ ⊗[ℝ] A₁) →ₗc[ℂ] (ℂ ⊗[ℝ] A₂)) (hφ : Function.Injective φ)
    (τ : CompactType A₁) (c : RationalRepresentation A₁ U) :
    (corestrictCompactType φ hφ τ).isotypic (corestrictRationalComodule φ c) = τ.isotypic c := by
  let _ := τ.action
  let _ := c
  let _ := corestrictRationalComodule φ τ.action
  let _ := corestrictRationalComodule φ c
  let E := corestrictHomEquiv_of_injective φ hφ τ.action c
  change (⨆ f : Hom ℂ (ℂ ⊗[ℝ] A₂) (Fin τ.dim → ℂ) U, LinearMap.range f.toLinearMap) =
    ⨆ f : Hom ℂ (ℂ ⊗[ℝ] A₁) (Fin τ.dim → ℂ) U, LinearMap.range f.toLinearMap
  exact le_antisymm
    (iSup_le fun f => le_iSup_of_le (E.symm f) le_rfl)
    (iSup_le fun f => le_iSup_of_le (E f) le_rfl)

end ClassicalFPP
