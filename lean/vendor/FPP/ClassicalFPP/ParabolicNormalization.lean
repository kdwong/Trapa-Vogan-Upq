import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Complex.Basic

noncomputable section

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {p n V : Type*} [LieRing p] [LieAlgebra ℂ p]
  [AddCommGroup n] [Module ℂ n] [FiniteDimensional ℂ n]
  [AddCommGroup V] [Module ℂ V]

/-- The infinitesimal normalization attached to the action on the
nilradical is half of its trace. -/
def parabolicHalfTrace (adN : p →ₗ⁅ℂ⁆ Module.End ℂ n) : p →ₗ[ℂ] ℂ :=
  (1 / 2 : ℂ) • (LinearMap.trace ℂ n).comp adN.toLinearMap

omit [FiniteDimensional ℂ n] in
@[simp] theorem parabolicHalfTrace_lie (adN : p →ₗ⁅ℂ⁆ Module.End ℂ n) (x y : p) :
    parabolicHalfTrace adN ⁅x, y⁆ = 0 := by
  change (1 / 2 : ℂ) * LinearMap.trace ℂ n (adN ⁅x, y⁆) = 0
  rw [adN.map_lie, LinearMap.trace_lie, mul_zero]

/-- Add the scalar character `ν + ρ` to the inducing Lie algebra
representation, where `ρ` is half of the trace on the nilradical. -/
def normalizedInducingAction (π : p →ₗ⁅ℂ⁆ Module.End ℂ V)
    (adN : p →ₗ⁅ℂ⁆ Module.End ℂ n) (ν : p →ₗ[ℂ] ℂ)
    (hν : ∀ x y : p, ν ⁅x, y⁆ = 0) : p →ₗ⁅ℂ⁆ Module.End ℂ V where
  toLinearMap := π.toLinearMap + (LinearMap.lsmul ℂ V).comp (ν + parabolicHalfTrace adN)
  map_lie' := by
    intro x y
    change π ⁅x, y⁆ + (ν ⁅x, y⁆ + parabolicHalfTrace adN ⁅x, y⁆) •
        (1 : Module.End ℂ V) =
      ⁅π x + (ν x + parabolicHalfTrace adN x) • (1 : Module.End ℂ V),
        π y + (ν y + parabolicHalfTrace adN y) • (1 : Module.End ℂ V)⁆
    rw [π.map_lie, hν, parabolicHalfTrace_lie]
    let a := ν x + parabolicHalfTrace adN x
    let b := ν y + parabolicHalfTrace adN y
    change ⁅π x, π y⁆ + (0 + 0 : ℂ) • (1 : Module.End ℂ V) =
      ⁅π x + a • (1 : Module.End ℂ V), π y + b • (1 : Module.End ℂ V)⁆
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_add, smul_smul, zero_smul, add_zero, mul_comm a b]
    abel

omit [FiniteDimensional ℂ n] in
/-- The normalized action restricts to the original action wherever both
scalar characters vanish. -/
theorem normalizedInducingAction_eq_of_vanishes (π : p →ₗ⁅ℂ⁆ Module.End ℂ V)
    (adN : p →ₗ⁅ℂ⁆ Module.End ℂ n) (ν : p →ₗ[ℂ] ℂ)
    (hν : ∀ x y : p, ν ⁅x, y⁆ = 0) (x : p)
    (hνx : ν x = 0) (hρx : parabolicHalfTrace adN x = 0) :
    normalizedInducingAction π adN ν hν x = π x := by
  change π x + (ν x + parabolicHalfTrace adN x) • (1 : Module.End ℂ V) = π x
  simp [hνx, hρx]

end ClassicalFPP
