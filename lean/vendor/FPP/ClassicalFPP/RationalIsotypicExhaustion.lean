import ClassicalFPP.CompactTypeExistence
import ClassicalFPP.HarishChandraSubquotients

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.CompactType

universe u

open RationalComodule TauCeti.Subcomodule

variable {A₀ : Type*} {V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup V] [Module ℂ V]

/-- The full isotypic space is a rational subcomodule. -/
def isotypicComodule (τ : CompactType A₀) (c : RationalRepresentation A₀ V) :
    letI := c
    TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) V :=
  letI := c
  letI := τ.action
  ⨆ f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V, f.range

@[simp] theorem isotypicComodule_toSubmodule (τ : CompactType A₀)
    (c : RationalRepresentation A₀ V) :
    letI := c
    (τ.isotypicComodule c).toSubmodule = τ.isotypic c := by
  let := c
  let := τ.action
  simp only [isotypicComodule, iSup_toSubmodule, TauCeti.Comodule.Hom.range_toSubmodule,
    CompactType.isotypic]

/-- Linear reductivity makes the actual rational compact types span every representation. -/
theorem iSup_isotypic_eq_top (c : RationalRepresentation A₀ V)
    (hred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) :
    (⨆ τ : CompactType A₀, τ.isotypic c) = ⊤ := by
  let := c
  let S := ⨆ τ : CompactType A₀, τ.isotypicComodule c
  have he : S.toSubmodule = ⨆ τ : CompactType A₀, τ.isotypic c := by
    simp only [S, iSup_toSubmodule, isotypicComodule_toSubmodule]
  suffices hS : S = ⊤ by rw [← he, hS, top_toSubmodule]
  by_contra hS
  have hne : S.carrier ≠ ⊤ := fun h ↦ hS (toSubmodule_eq_top.mp h)
  let Q := V ⧸ S.carrier
  let : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hne
  let := quotient S
  obtain ⟨τ, f, hf⟩ := exists_occurring_compactType (quotient S)
  let := τ.action
  let q := quotientMap S
  obtain ⟨g, hg⟩ := postcompose_surjective hred q S.carrier.mkQ_surjective f
  apply hf
  apply LinearMap.ext
  intro u
  have hu := DFunLike.congr_fun hg u
  change q (g u) = f u at hu
  have hgu : g u ∈ S := by
    change g u ∈ S.toSubmodule
    rw [he]
    exact (le_iSup (fun τ : CompactType A₀ ↦ τ.isotypic c) τ)
      ((le_iSup (fun f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V ↦
        LinearMap.range f.toLinearMap) g) ⟨u, rfl⟩)
  exact hu.symm.trans (Submodule.Quotient.mk_eq_zero S.carrier |>.mpr hgu)

end ClassicalFPP.CompactType
