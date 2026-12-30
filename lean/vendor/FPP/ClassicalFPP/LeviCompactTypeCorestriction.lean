import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.InjectiveCorestriction

/-! Simple rational Levi types under injective coordinate morphisms. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.LeviCompactType

universe u
variable {B C : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]

/-- Transport of a simple rational type along an injective coordinate morphism. -/
def corestrict (φ : B →ₗc[ℂ] C) (hφ : Function.Injective φ) (τ : LeviCompactType B) :
    LeviCompactType C where
  dim := τ.dim
  action := corestrictRationalComodule φ τ.action
  simple := by
    let E := corestrictSubcomoduleOrderIso φ hφ τ.action
    refine ⟨τ.simple.1, fun S ↦ ?_⟩
    rcases τ.simple.2 (E.symm S) with h | h
    · exact Or.inl (by simpa only [E.apply_symm_apply, E.map_bot] using congrArg E h)
    · exact Or.inr (by simpa only [E.apply_symm_apply, E.map_top] using congrArg E h)

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- Occurrence is preserved and reflected by the existing equivalence of rational Hom spaces. -/
theorem occurs_corestrict_iff (φ : B →ₗc[ℂ] C) (hφ : Function.Injective φ)
    (τ : LeviCompactType B) (c : TauCeti.Comodule ℂ B V) :
    (τ.corestrict φ hφ).Occurs (corestrictRationalComodule φ c) ↔ τ.Occurs c := by
  let E := corestrictHomEquiv_of_injective φ hφ τ.action c
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨E.symm f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨E f, hf⟩

/-- Transport leaves every full isotypic subspace unchanged. -/
theorem isotypic_corestrict (φ : B →ₗc[ℂ] C) (hφ : Function.Injective φ)
    (τ : LeviCompactType B) (c : TauCeti.Comodule ℂ B V) :
    (τ.corestrict φ hφ).isotypic (corestrictRationalComodule φ c) = τ.isotypic c := by
  letI := τ.action
  letI := c
  letI := corestrictRationalComodule φ τ.action
  letI := corestrictRationalComodule φ c
  let E := corestrictHomEquiv_of_injective φ hφ τ.action c
  change (⨆ f : Hom ℂ C (Fin τ.dim → ℂ) V, LinearMap.range f.toLinearMap) =
    ⨆ f : Hom ℂ B (Fin τ.dim → ℂ) V, LinearMap.range f.toLinearMap
  exact le_antisymm
    (iSup_le fun f ↦ le_iSup_of_le (E.symm f) le_rfl)
    (iSup_le fun f ↦ le_iSup_of_le (E f) le_rfl)

end ClassicalFPP.LeviCompactType
