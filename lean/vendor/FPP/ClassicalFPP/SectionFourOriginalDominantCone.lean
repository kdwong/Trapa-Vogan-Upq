import ClassicalFPP.SectionFourOriginalRhoCoordinates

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
local notation "W" => Module.Dual ℂ 𝔱

/-- Dominance is imposed by the actual original full roots positive on
the specified real Cartan element. -/
def OriginalFullDominant (b v : Fin n → ℝ) : Prop :=
  ∀ α : (𝔱).root, 0 < (α.1 (originalNativeFullCartanParameter n b)).re →
    0 ≤ (α.1 (originalNativeFullCartanParameter n v)).re

theorem originalFullDominant_iff_rootSet (b v : Fin n → ℝ) :
    OriginalFullDominant n b v ↔
      ∀ χ ∈ originalFullRootSet n, 0 < (χ (originalNativeFullCartanParameter n b)).re →
        0 ≤ (χ (originalNativeFullCartanParameter n v)).re := by
  constructor
  · intro hd χ hχ hp
    obtain ⟨α, he⟩ := (originalFullRootSet_mem_iff n χ).mp hχ
    have hp' : 0 < ((α.1.toLinear : W) (originalNativeFullCartanParameter n b)).re := by
      simpa only [he] using hp
    have hv := hd α hp'
    change 0 ≤ ((α.1.toLinear : W) (originalNativeFullCartanParameter n v)).re at hv
    simpa only [he] using hv
  · intro hd α hp
    exact hd (α.1.toLinear : W) ((originalFullRootSet_mem_iff n _).mpr ⟨α, rfl⟩) hp

/-- Signed original Cartan changes preserve full-root dominance. -/
theorem originalFullDominant_signed_iff (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (b v : Fin n → ℝ) :
    OriginalFullDominant n b v ↔ OriginalFullDominant n
      (signedRealCoordinateChange σ ε b) (signedRealCoordinateChange σ ε v) := by
  let F : W ≃ₗ[ℂ] W := originalSignedWeightEquiv n σ ε
  have hs : (originalFullRootSet n).image F = originalFullRootSet n :=
    originalSignedWeightEquiv_rootSet n σ ε
  have he (χ : W) (w : Fin n → ℝ) :
      F χ (originalNativeFullCartanParameter n w) =
        χ (originalNativeFullCartanParameter n (signedRealCoordinateChange σ ε w)) := by
    change χ (originalSignedCartanEquiv n σ ε (originalNativeFullCartanParameter n w)) = _
    rw [originalSignedCartanEquiv_parameter]
  rw [originalFullDominant_iff_rootSet, originalFullDominant_iff_rootSet]
  constructor
  · intro hd χ hχ hp
    have hf : F χ ∈ originalFullRootSet n := by
      rw [← hs]
      exact Finset.mem_image.mpr ⟨χ, hχ, rfl⟩
    have hp' : 0 < (F χ (originalNativeFullCartanParameter n b)).re := by
      rw [he]
      exact hp
    have hv := hd (F χ) hf hp'
    simpa only [he] using hv
  · intro hd χ hχ hp
    rw [← hs] at hχ
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hχ
    have hp' : 0 < (ψ (originalNativeFullCartanParameter n (signedRealCoordinateChange σ ε b))).re := by
      simpa only [he] using hp
    have hv := hd ψ hψ hp'
    simpa only [he] using hv

theorem originalFullRootFunctional_real_evaluation (p q : Fin n ⊕ Fin n) (v : Fin n → ℝ) :
    (originalFullRootFunctional n p q (originalNativeFullCartanParameter n v)).re =
      signedRealDiagonal v p - signedRealDiagonal v q := by
  cases p <;> cases q <;>
    simp [originalFullRootFunctional, nativeSignedDiagonal, signedRealDiagonal,
      originalNativeFullCartanCoordinates_parameter]

/-- The actual full dominant cone of an ordered positive chamber is
exactly the closed nonnegative antitone type C chamber. -/
theorem originalFullDominant_ordered_iff (b : Fin n → ℝ) (hb : StrictAnti b)
    (hbpos : ∀ i, 0 < b i) (v : Fin n → ℝ) :
    OriginalFullDominant n b v ↔ Antitone v ∧ ∀ i, 0 ≤ v i := by
  constructor
  · intro hd
    constructor
    · intro i j hij
      by_cases heq : i = j
      · subst j
        exact le_rfl
      obtain ⟨α, he⟩ := exists_originalNativeFull_root_of_pair n
        (Sum.inl i) (Sum.inl j) (by simpa using heq)
      have hp : 0 < (α.1 (originalNativeFullCartanParameter n b)).re := by
        change 0 < ((α.1.toLinear : W) (originalNativeFullCartanParameter n b)).re
        rw [he, originalFullRootFunctional_real_evaluation]
        change 0 < b i - b j
        exact sub_pos.mpr (hb (lt_of_le_of_ne hij heq))
      have hv := hd α hp
      change 0 ≤ ((α.1.toLinear : W) (originalNativeFullCartanParameter n v)).re at hv
      rw [he, originalFullRootFunctional_real_evaluation] at hv
      change 0 ≤ v i - v j at hv
      linarith
    · intro i
      obtain ⟨α, he⟩ := exists_originalNativeFull_root_of_pair n
        (Sum.inl i) (Sum.inr i) (by simp)
      have hp : 0 < (α.1 (originalNativeFullCartanParameter n b)).re := by
        change 0 < ((α.1.toLinear : W) (originalNativeFullCartanParameter n b)).re
        rw [he, originalFullRootFunctional_real_evaluation]
        change 0 < b i - -b i
        linarith [hbpos i]
      have hv := hd α hp
      change 0 ≤ ((α.1.toLinear : W) (originalNativeFullCartanParameter n v)).re at hv
      rw [he, originalFullRootFunctional_real_evaluation] at hv
      change 0 ≤ v i - -v i at hv
      linarith
  · rintro ⟨hv, hvpos⟩ α hp
    obtain ⟨a, ha⟩ := exists_ordered_positive_root n b hb hbpos α hp
    change 0 ≤ ((α.1.toLinear : W) (originalNativeFullCartanParameter n v)).re
    rw [ha]
    cases hs : a.val.2.2 with
    | false =>
      have hh := hv a.property.1
      simp [originalOrderedPositiveRoot, originalFullCoordinate, hs,
        originalNativeFullCartanCoordinates_parameter]
      linarith
    | true =>
      simpa [originalOrderedPositiveRoot, originalFullCoordinate, hs,
        originalNativeFullCartanCoordinates_parameter] using
        add_nonneg (hvpos a.val.1) (hvpos a.val.2.1)

theorem originalFullDominant_regular_iff (b : Fin n → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) (v : Fin n → ℝ) :
    OriginalFullDominant n b v ↔
      Antitone (signedRealCoordinateChange (originalRegularAbsoluteOrder b hb)
        (originalRegularPositiveSigns b hb) v) ∧
      ∀ i, 0 ≤ signedRealCoordinateChange (originalRegularAbsoluteOrder b hb)
        (originalRegularPositiveSigns b hb) v i :=
  (originalFullDominant_signed_iff n _ _ b v).trans
    (originalFullDominant_ordered_iff n _
      (originalRegularSignedChange_strictAnti b hb)
      (originalRegularSignedChange_positive b hb) _)

theorem originalLowestFullDominant_iff (μ : Fin n → ℤ) (hμ : Antitone μ) (v : Fin n → ℝ) :
    OriginalFullDominant n (originalLowestPositiveVector μ) v ↔
      Antitone (signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
        (originalLowestPositiveSigns n μ hμ) v) ∧
      ∀ i, 0 ≤ signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
        (originalLowestPositiveSigns n μ hμ) v i :=
  originalFullDominant_regular_iff n _ (originalLowestPositiveVector_signed_injective μ hμ) v

/-- The cone comparison is for the actual original compact weight
form and the actual lowest-weight-dependent full positive system. -/
theorem originalLowestWeightDominant_iff (μ : Fin n → ℤ) (hμ : Antitone μ)
    (v : Fin n → ℝ) :
    (∀ α : (𝔱).root, (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ originalNativeCompactWeightForm n
        (originalNativeCompactWeight n (fun i ↦ (v i : ℂ)))
        (α.1.toLinear.comp (originalNativeCartanEquiv n).toLinearMap)) ↔
      Antitone (signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
        (originalLowestPositiveSigns n μ hμ) v) ∧
      ∀ i, 0 ≤ signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
        (originalLowestPositiveSigns n μ hμ) v i := by
  rw [← originalLowestFullDominant_iff n μ hμ v]
  constructor
  · intro hd α hp
    have hv := hd α ((originalLowestPositiveCartan n μ hμ).rootBase_isPos_iff α |>.mpr hp)
    simpa only [originalNativeCompactWeightForm_full_root] using hv
  · intro hd α hp
    have hv := hd α ((originalLowestPositiveCartan n μ hμ).rootBase_isPos_iff α |>.mp hp)
    simpa only [originalNativeCompactWeightForm_full_root] using hv

end ClassicalFPP.SectionFour
