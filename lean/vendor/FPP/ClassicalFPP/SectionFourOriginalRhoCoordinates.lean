import ClassicalFPP.SectionFourOriginalLowestRho
import ClassicalFPP.SectionFourOriginalShiftedDominance

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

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
local notation "𝔱" => originalNativeFullCartan n
local notation "𝔱c" => originalNativeCompactCartan n
local notation "W" => Module.Dual ℂ 𝔱
local notation "Wc" => Module.Dual ℂ 𝔱c
local notation "ψ" => originalNativeCompactWeightCoordinates n

/-- Restriction of actual full weights along the actual original
compact Cartan inclusion. -/
def originalFullWeightRestriction : W →ₗ[ℂ] Wc where
  toFun ν := ν.comp (originalNativeCartanEquiv n).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem originalFullCoordinate_compact_coordinates (i : Fin n) :
    ψ (originalFullWeightRestriction n (originalFullCoordinate n i)) = Pi.single i 1 := by
  ext k
  change originalNativeFullCartanCoordinates n
    (originalNativeCartanEquiv n (originalNativeCompactCartanBasis n k)) i = _
  rw [originalNativeCartanEquiv_coordinates]
  have he : originalNativeCompactCartanCoordinates n (originalNativeCompactCartanBasis n k) =
      Pi.single k 1 := by
    simp [originalNativeCompactCartanBasis, Pi.basisFun_apply]
  rw [he]
  simp [Pi.single_apply, eq_comm]

theorem originalNativeFullRho_compact_coordinates (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) :
    ψ (originalFullWeightRestriction n (originalNativeFullRho n b)) =
      ∑ i : Fin n, ((n : ℂ) - i.val) •
        (if originalRegularPositiveSigns b hb i then
          Pi.single (originalRegularAbsoluteOrder b hb i) 1
        else -Pi.single (originalRegularAbsoluteOrder b hb i) 1) := by
  let L : W →ₗ[ℂ] (Fin n → ℂ) := (ψ).comp (originalFullWeightRestriction n)
  have he := congrArg L (originalNativeFullRho_regular n b hb)
  change L (originalNativeFullRho n b) = _ at he
  rw [map_sum] at he
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  cases hs : originalRegularPositiveSigns b hb i <;>
    simp [L, hs, originalFullCoordinate_compact_coordinates]

theorem originalNativeFullRho_compact_coordinate_at_order (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) (k : Fin n) :
    ψ (originalFullWeightRestriction n (originalNativeFullRho n b))
      (originalRegularAbsoluteOrder b hb k) =
      if originalRegularPositiveSigns b hb k then ((n : ℂ) - k.val)
        else -((n : ℂ) - k.val) := by
  rw [originalNativeFullRho_compact_coordinates n b hb, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · cases hs : originalRegularPositiveSigns b hb k <;> simp [hs]
  · intro i _ hik
    have hσ : originalRegularAbsoluteOrder b hb i ≠ originalRegularAbsoluteOrder b hb k :=
      (originalRegularAbsoluteOrder b hb).injective.ne hik
    cases hs : originalRegularPositiveSigns b hb i <;>
      simp [hs, Pi.single_apply, hσ, Ne.symm hσ]
  · simp

/-- Real native coordinates of the actual full half-sum. -/
def originalRegularRhoCoordinates (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) (j : Fin n) : ℝ :=
  let i := (originalRegularAbsoluteOrder b hb).symm j
  if originalRegularPositiveSigns b hb i then (n : ℝ) - i.val else -((n : ℝ) - i.val)

theorem originalNativeFullRho_compact_real_coordinates (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) :
    ψ (originalFullWeightRestriction n (originalNativeFullRho n b)) =
      fun j ↦ (originalRegularRhoCoordinates n b hb j : ℂ) := by
  ext j
  have he := originalNativeFullRho_compact_coordinate_at_order n b hb
    ((originalRegularAbsoluteOrder b hb).symm j)
  cases hs : originalRegularPositiveSigns b hb ((originalRegularAbsoluteOrder b hb).symm j) <;>
    simpa [originalRegularRhoCoordinates, hs] using he

theorem originalRegularSignedChange_rho (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) (i : Fin n) :
    signedRealCoordinateChange (originalRegularAbsoluteOrder b hb)
      (originalRegularPositiveSigns b hb) (originalRegularRhoCoordinates n b hb) i =
        (n : ℝ) - i.val := by
  cases hs : originalRegularPositiveSigns b hb i <;>
    simp [signedRealCoordinateChange, originalRegularRhoCoordinates, hs]

theorem signedRealCoordinateChange_sub {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ε : Fin m → Bool) (v w : Fin m → ℝ) (i : Fin m) :
    signedRealCoordinateChange σ ε (fun j ↦ v j - w j) i =
      signedRealCoordinateChange σ ε v i - signedRealCoordinateChange σ ε w i := by
  cases hs : ε i <;> simp [signedRealCoordinateChange, hs] <;> ring

def originalLowestShiftedMinusRho (μ : Fin n → ℤ) : Wc :=
  originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) +
    (2 : ℕ) • originalNativeCompactRho n -
      originalFullWeightRestriction n (originalNativeFullRho n (originalLowestPositiveVector μ))

theorem originalLowestShiftedMinusRho_coordinates (μ : Fin n → ℤ) (hμ : Antitone μ) :
    ψ (originalLowestShiftedMinusRho n μ) =
      fun j ↦ (((site μ j : ℝ) -
        originalRegularRhoCoordinates n (originalLowestPositiveVector μ)
          (originalLowestPositiveVector_signed_injective μ hμ) j : ℝ) : ℂ) := by
  have hs : ψ (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) +
      (2 : ℕ) • originalNativeCompactRho n) = fun i ↦ (site μ i : ℂ) :=
    originalNativeCompact_shifted_weight_coordinates n μ
  change ψ ((originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) +
    (2 : ℕ) • originalNativeCompactRho n) -
      originalFullWeightRestriction n (originalNativeFullRho n (originalLowestPositiveVector μ))) = _
  rw [map_sub, hs, originalNativeFullRho_compact_real_coordinates n _
    (originalLowestPositiveVector_signed_injective μ hμ)]
  ext j
  simp

theorem originalNativeCompactWeightForm_sq_dist (v w : Fin n → ℝ) :
    originalNativeCompactWeightForm n
      (originalNativeCompactWeight n (fun i ↦ (v i : ℂ)) -
        originalNativeCompactWeight n (fun i ↦ (w i : ℂ)))
      (originalNativeCompactWeight n (fun i ↦ (v i : ℂ)) -
        originalNativeCompactWeight n (fun i ↦ (w i : ℂ))) =
      ∑ i : Fin n, (v i - w i) ^ 2 := by
  have hc : ψ (originalNativeCompactWeight n (fun i ↦ (v i : ℂ)) -
      originalNativeCompactWeight n (fun i ↦ (w i : ℂ))) =
      fun i ↦ ((v i - w i : ℝ) : ℂ) := by
    rw [map_sub, originalNativeCompactWeight_coordinates, originalNativeCompactWeight_coordinates]
    ext i
    simp
  rw [originalNativeCompactWeightForm_apply, hc]
  simp only [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.star_apply, Complex.star_def, Complex.mul_re, pow_two]

/-- The actual original shifted weight minus the actual full half-sum
has exactly the coordinates used in the type C chamber projection. -/
theorem originalLowestSignedChange_shift_minus_rho (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i : Fin n) :
    signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
      (originalLowestPositiveSigns n μ hμ)
      (fun j ↦ (site μ j : ℝ) -
        originalRegularRhoCoordinates n (originalLowestPositiveVector μ)
          (originalLowestPositiveVector_signed_injective μ hμ) j) i =
      ((site μ (originalLowestAbsoluteOrder n μ hμ i)).natAbs : ℝ) - (n : ℝ) + i.val := by
  rw [signedRealCoordinateChange_sub, originalLowestSignedChange_sites_absolute]
  change _ - signedRealCoordinateChange
    (originalRegularAbsoluteOrder (originalLowestPositiveVector μ)
      (originalLowestPositiveVector_signed_injective μ hμ))
    (originalRegularPositiveSigns (originalLowestPositiveVector μ)
      (originalLowestPositiveVector_signed_injective μ hμ))
    (originalRegularRhoCoordinates n (originalLowestPositiveVector μ)
      (originalLowestPositiveVector_signed_injective μ hμ)) i = _
  rw [originalRegularSignedChange_rho]
  ring

end ClassicalFPP.SectionFour
