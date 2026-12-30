import ClassicalFPP.FirstLevel
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.AlgebraActionRestriction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped MonoidAlgebra TensorProduct

namespace ClassicalFPP

variable {G U M : Type*} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]

/-- The kernel of the group-algebra action on a specified compact type. -/
abbrev actionKernel (τ : Representation ℂ G U) : Submodule ℂ ℂ[G] :=
  τ.asAlgebraHom.toLinearMap.ker

/-- The left regular action on the quotient by the kernel of a type. -/
def actionQuotientRepresentation (τ : Representation ℂ G U) :
    Representation ℂ G (ℂ[G] ⧸ actionKernel τ) :=
  (algebraActionRepresentation (MonoidAlgebra.of ℂ G) ℂ[G]).quotient
    (actionKernel τ) (fun g r hr => by
      change τ.asAlgebraHom (MonoidAlgebra.of ℂ G g * r) = 0
      rw [map_mul]
      change τ.asAlgebraHom (MonoidAlgebra.of ℂ G g) * τ.asAlgebraHom r = 0
      rw [show τ.asAlgebraHom r = 0 from hr, mul_zero])

@[simp] theorem actionQuotientRepresentation_mk (τ : Representation ℂ G U)
    (g : G) (r : ℂ[G]) :
    actionQuotientRepresentation τ g ((actionKernel τ).mkQ r) =
      (actionKernel τ).mkQ (MonoidAlgebra.of ℂ G g * r) := rfl

instance actionQuotient_finite (τ : Representation ℂ G U) [FiniteDimensional ℂ U] :
    FiniteDimensional ℂ (ℂ[G] ⧸ actionKernel τ) :=
  FiniteDimensional.of_injective τ.asAlgebraHom.toLinearMap.quotKerEquivRange.toLinearMap
    τ.asAlgebraHom.toLinearMap.quotKerEquivRange.injective

/-- The kernel of a type acts trivially on its full isotypic space. -/
theorem actionKernel_annihilates_isotypic (τ : Representation ℂ G U)
    (ρ : Representation ℂ G M) {r : ℂ[G]} (hr : r ∈ actionKernel τ)
    {x : M} (hx : x ∈ isotypic τ ρ) : ρ.asAlgebraHom r x = 0 := by
  have he : (ρ.asAlgebraHom r).comp (multiplicityEvaluation τ ρ) = 0 := by
    apply TensorProduct.ext'
    intro f u
    change ρ.asAlgebraHom r (f u) = 0
    have h := (IntertwiningMap.equivLinearMapAsModule τ ρ f).map_smul r
      (τ.asModuleEquiv.symm u)
    change f (τ.asAlgebraHom r u) = ρ.asAlgebraHom r (f u) at h
    rw [show τ.asAlgebraHom r = 0 from hr, LinearMap.zero_apply, map_zero] at h
    exact h.symm
  obtain ⟨t, rfl⟩ := hx
  exact LinearMap.congr_fun he t

end ClassicalFPP
