import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedPBW

/-! The enveloping algebra of a complementary root subalgebra realizes a Verma module. -/

noncomputable section
open TauCeti.UniversalEnvelopingAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.SectionFive

open Langlands.RealCoveringGroups
attribute [local instance] LieRing.ofAssociativeRing

theorem exists_enveloping_induced_equiv
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
    (k p : LieSubalgebra ℂ g) (hc : IsCompl p.toSubmodule k.toSubmodule)
    (d : k →ₗ⁅ℂ⁆ Module.End ℂ ℂ) :
    ∃ E : UniversalEnvelopingAlgebra ℂ p ≃ₗ[ℂ] compactLieInducedModule k d,
      ∀ u, E u = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl u •
        compactLieInducedGenerator k d 1 := by
  classical
  let bp := Module.finBasis ℂ p
  let bk := Module.finBasis ℂ k
  let i := TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl
  let F : UniversalEnvelopingAlgebra ℂ p →ₗ[ℂ] compactLieInducedModule k d :=
    (((Algebra.lsmul ℂ ℂ (compactLieInducedModule k d)).toLinearMap.flip
      (compactLieInducedGenerator k d 1)).comp i.toLinearMap)
  obtain ⟨L, hL, _⟩ := exists_compactLieInduced_PBW_equiv k d p.toSubmodule hc bp bk
  have hF : L.toLinearMap.comp F = bp.pbwBasis.repr.toLinearMap := by
    apply bp.pbwBasis.ext
    intro a
    change L (i (bp.pbwBasis a) • compactLieInducedGenerator k d 1) = bp.pbwBasis.repr (bp.pbwBasis a)
    rw [Module.Basis.repr_self, Module.Basis.pbwBasis_apply, map_pbwMonomial]
    simp only [i, TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
    convert hL a 1 using 1 <;> rfl
  refine ⟨bp.pbwBasis.repr.trans L.symm, fun u ↦ ?_⟩
  apply L.injective
  change L (L.symm (bp.pbwBasis.repr u)) = L (F u)
  rw [L.apply_symm_apply]
  exact (LinearMap.congr_fun hF u).symm

end ClassicalFPP.SectionFive
