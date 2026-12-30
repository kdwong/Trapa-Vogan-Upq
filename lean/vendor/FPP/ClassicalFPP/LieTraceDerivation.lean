import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Data.Complex.Basic

noncomputable section

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A finite-dimensional Lie algebra admitting a surjective derivation has
trace-free adjoint operators. -/
theorem trace_ad_eq_zero_of_surjective_derivation
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (D : Module.End ℂ L)
    (hD : ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆)
    (hs : Function.Surjective D) (x : L) :
    LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x) = 0 := by
  obtain ⟨y, rfl⟩ := hs x
  have he : LieAlgebra.ad ℂ L (D y) = ⁅D, LieAlgebra.ad ℂ L y⁆ := by
    ext z
    change ⁅D y, z⁆ = D ⁅y, z⁆ - ⁅y, D z⁆
    rw [hD]
    abel
  rw [he, LinearMap.trace_lie]

end ClassicalFPP
