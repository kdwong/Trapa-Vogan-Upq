import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.OneSidedHarishChandraProjection
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.HomogeneousChevalleyLifting
import Mathlib.LinearAlgebra.RootSystem.BaseChange

noncomputable section

open LieAlgebra
open Langlands.RealCoveringGroups

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]

/-- A complex Cartan subalgebra and a regular element defining its positive
system by the signs of the real parts of the root evaluations. -/
structure PositiveCartan (g : Type*) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsKilling ℂ g] where
  h : LieSubalgebra ℂ g
  [isCartan : h.IsCartanSubalgebra]
  positiveElement : h
  regular : ∀ α : h.root, (α.1 positiveElement).re ≠ 0

attribute [instance] PositiveCartan.isCartan

namespace PositiveCartan

variable (C : PositiveCartan g)

abbrev rootSystem := IsKilling.rootSystem C.h

private def realEvaluation : Module.Dual ℝ (Module.Dual ℂ C.h) :=
  Complex.reLm.comp ((Module.Dual.eval ℂ C.h C.positiveElement).restrictScalars ℝ)

private theorem exists_rootBase :
    ∃ B : C.rootSystem.Base, ∀ α, B.IsPos α ↔ 0 < (α.1 C.positiveElement).re := by
  obtain ⟨B, _, hpos⟩ := exists_complex_rootBase_of_real_functional C.rootSystem
    C.realEvaluation C.regular
  exact ⟨B, hpos⟩

def rootBase : C.rootSystem.Base := C.exists_rootBase.choose

theorem rootBase_isPos_iff (α : C.h.root) :
    C.rootBase.IsPos α ↔ 0 < (α.1 C.positiveElement).re :=
  C.exists_rootBase.choose_spec α

abbrev simpleRoots : Finset C.h.root := C.rootBase.support

abbrev realRootSystem := C.rootSystem.restrictScalars ℝ

/-- Dominance for the full complex root system, restricted to the real span
of its roots. No integrality is required. -/
abbrev DominantRealParameter :=
  {Λ : C.rootSystem.rootSpan ℝ //
    ∀ α ∈ C.simpleRoots, 0 ≤ C.realRootSystem.coroot' α Λ}

namespace DominantRealParameter

variable {C : PositiveCartan g} (Λ : C.DominantRealParameter)

/-- Evaluation of the real weight on the specified coroot. -/
abbrev pairCoroot (α : C.h.root) : ℝ := C.realRootSystem.coroot' α Λ.val

end DominantRealParameter

open scoped Classical in
/-- The half-sum of the roots in the chosen positive system. -/
def rho : Module.Dual ℂ C.h :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : C.h.root ↦ 0 < (α.1 C.positiveElement).re), C.rootSystem.root α

abbrev Center (_C : PositiveCartan g) := Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)

/-- The opposite Harish–Chandra projection for the chosen positive system. -/
def oppositeProjection : C.Center →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ C.h :=
  (existsUnique_opposite_harishChandra_projection_positive
    C.h C.positiveElement C.regular).exists.choose

private def shiftedWeight (lam : Module.Dual ℂ C.h) : C.h →ₗ⁅ℂ⁆ ℂ :=
  { (lam + C.rho) with
    map_lie' := by
      intro X Y
      change (lam + C.rho) ⁅X, Y⁆ = ⁅(lam + C.rho) X, (lam + C.rho) Y⁆
      rw [LieModule.IsTrivial.trivial, map_zero]
      exact (sub_eq_zero.mpr (mul_comm _ _)).symm }

/-- The character attached to a complex Cartan parameter is evaluation at
`λ + ρ` of the opposite projection. -/
def centralCharacter (lam : Module.Dual ℂ C.h) : C.Center →ₐ[ℂ] ℂ :=
  (UniversalEnvelopingAlgebra.lift ℂ (C.shiftedWeight lam)).comp C.oppositeProjection

/-- Complex Cartan parameters define the same character exactly when they
belong to the same orbit of the full Weyl group. -/
theorem centralCharacter_eq_iff (lam μ : Module.Dual ℂ C.h) :
    C.centralCharacter lam = C.centralCharacter μ ↔
      ∃ w : C.rootSystem.weylGroup, lam = w.1.weightEquiv C.rootSystem C.rootSystem μ := by
  have hp := (existsUnique_opposite_harishChandra_projection_positive
    C.h C.positiveElement C.regular).exists.choose_spec
  obtain ⟨_, _, _, _, _, horbit⟩ := opposite_harishChandra_surjective
    C.h C.positiveElement C.regular C.oppositeProjection hp
  exact (horbit (C.shiftedWeight lam) (C.shiftedWeight μ)).trans (by
    change
      (∃ w : C.rootSystem.weylGroup,
        (lam + C.rho) - C.rho = w.1.weightEquiv C.rootSystem C.rootSystem ((μ + C.rho) - C.rho)) ↔ _
    simp only [add_sub_cancel_right])

namespace DominantRealParameter

variable {C : PositiveCartan g} (Λ : C.DominantRealParameter)

abbrev centralCharacter : C.Center →ₐ[ℂ] ℂ := C.centralCharacter Λ.val.val

end DominantRealParameter
end PositiveCartan
end ClassicalFPP
