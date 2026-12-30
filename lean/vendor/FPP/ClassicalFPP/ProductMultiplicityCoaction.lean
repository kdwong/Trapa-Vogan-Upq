import ClassicalFPP.CommutingTensorDecomposition
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.RationalComoduleProduct
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.AlgebraActionRestriction

noncomputable section

open WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule

namespace ClassicalFPP

variable {A B V M : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
  [AddCommGroup M] [Module ℂ M] [Module A M] [Module B M]
  [IsScalarTower ℂ A M] [IsScalarTower ℂ B M] [SMulCommClass A B M]

/-- Evaluation is linear for the commuting factor algebra. -/
def moduleHomEvaluation (v : V) : (V →ₗ[A] M) →ₗ[B] M := LinearMap.applyₗ' B v

/-- Evaluation at a nonzero vector of a simple first factor is injective. -/
theorem moduleHomEvaluation_injective [IsSimpleModule A V] {v : V} (hv : v ≠ 0) :
    Function.Injective (moduleHomEvaluation (A := A) (B := B) (M := M) v) := by
  intro f g h
  change f v = g v at h
  have hz : (f - g) v = 0 := sub_eq_zero.mpr h
  rcases (f - g).injective_or_eq_zero with hi | he
  · exact False.elim (hv (hi (hz.trans (f - g).map_zero.symm)))
  · exact sub_eq_zero.mp he

variable {C K : Type*} [CommRing C] [HopfAlgebra ℂ C] [Group K]

/-- The multiplicity factor in Corollary 10.2 inherits a rational compact action
through its injective evaluation into the ambient module. -/
theorem exists_moduleHom_rational_coaction [IsSimpleModule A V]
    (c : TauCeti.Comodule ℂ C M) (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (κ : K →* B) (hκ : ∀ k m, κ k • m = atPoint (ε k).ofConv c m)
    (v : V) (hv : v ≠ 0) :
    ∃ d : TauCeti.Comodule ℂ C (V →ₗ[A] M),
      ((moduleHomEvaluation (A := A) (B := B) v).restrictScalars ℂ).rTensor C ∘ₗ d.coact =
        c.coact ∘ₗ (moduleHomEvaluation (A := A) (B := B) v).restrictScalars ℂ ∧
      ∀ k f, atPoint (ε k).ofConv d f = κ k • f := by
  let j := (moduleHomEvaluation (A := A) (B := B) (M := M) v).restrictScalars ℂ
  have hj : Function.Injective j := moduleHomEvaluation_injective (A := A) (B := B) (M := M) hv
  let S := subcomoduleOfSeparatingPoints (fun k => (ε k).ofConv) hε c j.range
    (fun k m hm => by
      obtain ⟨f, rfl⟩ := hm
      exact ⟨κ k • f, hκ k (f v)⟩)
  let E : (V →ₗ[A] M) ≃ₗ[ℂ] S := LinearEquiv.ofInjective j hj
  let d := transport S.instComodule E
  let _ := c
  let _ := d
  let F : Hom ℂ C (V →ₗ[A] M) M := S.subtype.comp (transportHom S.instComodule E)
  refine ⟨d, F.map_coact, ?_⟩
  intro k f
  apply hj
  change F (atPoint (ε k).ofConv d f) = κ k • (f v)
  exact (atPoint_natural (ε k).ofConv F.toLinearMap F.map_coact f).symm.trans (hκ k (f v)).symm

end ClassicalFPP
