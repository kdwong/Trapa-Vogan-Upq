import SharedGK.Modules.Basic
import SharedGK.CharacterTwists.CharacterData
import SharedGK.Modules.CoactionMaps
import ClassicalFPP.RationalTrace
import ClassicalFPP.DeterminantDifferential


noncomputable section

set_option backward.isDefEq.respectTransparency false

open HopfAlgebra TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.GKCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g}

variable {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ B V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (hc : P.Equations c σ)

/-- The determinant coefficient of the actual finite-dimensional joint module. -/
def determinantCoefficient : B :=
  letI := c
  Matrix.det (coefficientMatrix (C := B) (Module.finBasis ℂ V))

private theorem determinantCoefficient_groupLike :
    IsGroupLikeElem ℂ (determinantCoefficient c) := by
  letI := c
  exact isGroupLikeElem_det_coefficientMatrix (Module.finBasis ℂ V)

include hc in
private theorem pairAction_trace_rational (x : g) :
    ((LinearMap.trace ℂ V).comp σ.toLinearMap).rTensor B (P.adjoint.coact x) =
      LinearMap.trace ℂ V (σ x) ⊗ₜ[ℂ] (1 : B) := by
  letI := P.adjoint
  letI := c
  letI := tensor ℂ B g V
  obtain ⟨F, hF⟩ := hc.2
  apply trace_rational σ.toLinearMap
  intro y v
  have h := F.map_coact_apply (y ⊗ₜ[ℂ] v)
  have he : F (y ⊗ₜ[ℂ] v) = σ y v := by
    change F.toLinearMap (y ⊗ₜ[ℂ] v) = _
    rw [hF, TensorProduct.lift.tmul]
    rfl
  rw [hF, tensor_coact, tensorCoact_tmul, he] at h
  exact h.symm

/-- The determinant power is constructed from the original coaction and
its infinitesimal trace. -/
def determinantCharacter (n : ℕ) : PairCharacter P where
  value := ⟨determinantCoefficient c ^ n, (determinantCoefficient_groupLike c).pow⟩
  differential :=
    { toLinearMap := (n : ℂ) • ((LinearMap.trace ℂ V).comp σ.toLinearMap)
      map_lie' := by
        intro x y
        change (n : ℂ) * LinearMap.trace ℂ V (σ ⁅x, y⁆) = ⁅_, _⁆
        rw [σ.map_lie, LinearMap.trace_lie, mul_zero, Ring.lie_def, mul_comm, sub_self] }
  adjoint := by
    intro x
    change ((n : ℂ) • ((LinearMap.trace ℂ V).comp σ.toLinearMap)).rTensor B
      (P.adjoint.coact x) = ((n : ℂ) * LinearMap.trace ℂ V (σ x)) ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, pairAction_trace_rational c σ hc]
    exact TensorProduct.smul_tmul' _ _ _
  tangent := by
    intro D
    letI := c
    change (n : ℂ) * LinearMap.trace ℂ V (σ (P.inclusion D)) =
      tangentFunctional B D (determinantCoefficient c ^ n)
    rw [tangentFunctional_groupLike_pow ⟨_, determinantCoefficient_groupLike c⟩]
    unfold determinantCoefficient
    rw [tangent_det_coefficientMatrix, ← hc.1 D]

/-- The infinitesimal character of the determinant is the trace. -/
theorem determinantCharacter_one_apply (x : g) :
    (determinantCharacter c σ hc 1).differential x = LinearMap.trace ℂ V (σ x) := by
  change (↑(1 : ℕ) : ℂ) * LinearMap.trace ℂ V (σ x) = _
  rw [Nat.cast_one, one_mul]

@[simp] theorem determinantCharacter_one_value :
    ((determinantCharacter c σ hc 1).value : B) = determinantCoefficient c :=
  pow_one _

end ClassicalFPP.GKCoordinates
