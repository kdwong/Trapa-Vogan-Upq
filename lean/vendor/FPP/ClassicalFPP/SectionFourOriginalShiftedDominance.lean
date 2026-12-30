import ClassicalFPP.SectionFourOriginalCompactRho
import ClassicalFPP.SectionFourOriginalLowestCartan

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "𝔱c" => originalNativeCompactCartan n
local notation "𝔱" => originalNativeFullCartan n
local notation "W" => Module.Dual ℂ 𝔱c
local notation "D" => originalNativeCompactWeightData n
local notation "ψ" => originalNativeCompactWeightCoordinates n

def originalNativeCompactRho : W := (D).rho

theorem originalNativeCompactCartanBasis_repr (T : 𝔱c) (i : Fin n) :
    (originalNativeCompactCartanBasis n).repr T i =
      originalNativeCompactCartanCoordinates n T i := by
  simp [originalNativeCompactCartanBasis, Module.Basis.map_repr, Pi.basisFun_repr]

theorem originalNativeCompactWeight_eval_coordinates (ν : W) (T : 𝔱c) :
    ν T = ∑ i : Fin n, ψ ν i * originalNativeCompactCartanCoordinates n T i := by
  have he := congrArg ν ((originalNativeCompactCartanBasis n).sum_repr T)
  rw [map_sum] at he
  have hs : (∑ i : Fin n,
      ν ((originalNativeCompactCartanBasis n).repr T i • originalNativeCompactCartanBasis n i)) =
      ∑ i : Fin n, ψ ν i * originalNativeCompactCartanCoordinates n T i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, originalNativeCompactCartanBasis_repr]
    change originalNativeCompactCartanCoordinates n T i *
      ν (originalNativeCompactCartanBasis n i) =
        ν (originalNativeCompactCartanBasis n i) * originalNativeCompactCartanCoordinates n T i
    exact mul_comm _ _
  exact he.symm.trans hs

theorem originalNativeCompactCartanCoordinates_parameter (v : Fin n → ℝ) :
    originalNativeCompactCartanCoordinates n (originalNativeCompactCartanParameter n v) =
      fun i ↦ (v i : ℂ) := by
  change (originalNativeCompactLieEquiv n
    (originalNativeCompactCartanParameter n v).val).diag = _
  rw [originalNativeCompactLieEquiv_parameter]
  simp

/-- The Euclidean pairing with a real-coordinate weight is evaluation
on the corresponding actual compact Cartan element. -/
theorem originalNativeCompactWeightForm_real_evaluation (v : Fin n → ℝ) (ν : W) :
    originalNativeCompactWeightForm n
      (originalNativeCompactWeight n (fun i ↦ (v i : ℂ))) ν =
        (ν (originalNativeCompactCartanParameter n v)).re := by
  rw [originalNativeCompactWeightForm_apply, originalNativeCompactWeight_coordinates,
    originalNativeCompactWeight_eval_coordinates,
    originalNativeCompactCartanCoordinates_parameter]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  exact mul_comm _ _

/-- The full-root pairing is computed on the original full Cartan, using
the actual compact-to-full inclusion. -/
theorem originalNativeCompactWeightForm_full_root (v : Fin n → ℝ) (α : (𝔱).root) :
    originalNativeCompactWeightForm n
      (originalNativeCompactWeight n (fun i ↦ (v i : ℂ)))
      (α.1.toLinear.comp (originalNativeCartanEquiv n).toLinearMap) =
        (α.1 (originalNativeFullCartanParameter n v)).re := by
  rw [originalNativeCompactWeightForm_real_evaluation]
  rfl

theorem originalNativeCompact_shifted_weight_eq (μ : Fin n → ℤ) :
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) + (2 : ℕ) • originalNativeCompactRho n : W) =
      originalNativeCompactWeight n (fun i ↦ (site μ i : ℂ)) := by
  apply originalNativeCompactWeightCoordinates_injective n
  exact (originalNativeCompact_shifted_weight_coordinates n μ).trans
    (originalNativeCompactWeight_coordinates n (fun i ↦ (site μ i : ℂ))).symm

/-- Dominance of the actual lowest weight plus twice compact rho for
the positive full system selected from that lowest weight. -/
theorem originalLowestShiftedWeight_dominant (μ : Fin n → ℤ) (hμ : Antitone μ)
    (α : (𝔱).root)
    (hα : (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α) :
    0 ≤ originalNativeCompactWeightForm n
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) + (2 : ℕ) • originalNativeCompactRho n)
      (α.1.toLinear.comp (originalNativeCartanEquiv n).toLinearMap) := by
  have he := originalNativeCompact_shifted_weight_eq n μ
  change 0 ≤ originalNativeCompactWeightForm n
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) + (2 : ℕ) • originalNativeCompactRho n)
    (α.1.toLinear.comp (originalNativeCartanEquiv n).toLinearMap)
  rw [he]
  have hv : (fun i ↦ (site μ i : ℂ)) =
      (fun i ↦ ((site μ i : ℝ) : ℂ)) := by ext i; simp
  rw [hv, originalNativeCompactWeightForm_full_root]
  exact originalLowestPositiveCartan_site_nonnegative n μ hμ α hα

end ClassicalFPP.SectionFour
