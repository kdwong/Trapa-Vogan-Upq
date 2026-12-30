import ClassicalFPP.SectionFourPositiveCharacters
import ClassicalFPP.SectionFourOriginalTwistWeights

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 300000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "K" => (P).k
local notation "t" => originalNativeCompactCartan n
local notation "F" => originalNativeCompactLieEquiv n
local notation "N" => originalNativeSymplecticMatrixCoordinates n
local notation "D" => originalNativeCompactWeightData n

private theorem compact_matrix_line_full_root (i j : Fin n) (z : ℂ) (X : K)
    (hX : (F) X = Matrix.single i j z) :
    X.val ∈ rootSpace (originalNativeFullCartan n)
      (originalFullRootFunctional n (.inl i) (.inl j) : originalNativeFullCartan n → ℂ) := by
  apply (originalNativeFull_genWeightSpace_iff n _ X.val).mpr
  intro p q hpq H
  have hm := originalNativeCompactLieEquiv_coordinates n X
  rw [hX] at hm
  have he := congrArg (fun Y : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ Y.val) hm
  rw [he] at hpq
  rcases p with p | p <;> rcases q with q | q
  · change Matrix.single i j z p q ≠ 0 at hpq
    simp only [Matrix.single_apply] at hpq
    split at hpq
    · obtain ⟨rfl, rfl⟩ := ‹i = p ∧ j = q›
      rfl
    · exact (hpq rfl).elim
  · exact (hpq rfl).elim
  · exact (hpq rfl).elim
  · change -Matrix.single i j z q p ≠ 0 at hpq
    simp only [Matrix.single_apply] at hpq
    split at hpq
    · obtain ⟨rfl, rfl⟩ := ‹i = q ∧ j = p›
      change (originalNativeFullCartanCoordinates n H) i -
          (originalNativeFullCartanCoordinates n H) j =
        -(originalNativeFullCartanCoordinates n H) j -
          -(originalNativeFullCartanCoordinates n H) i
      ring
    · exact (hpq (neg_zero)).elim

/-- Monotonicity of the actual signed contents puts every positive
compact root space in the original nonnegative parabolic. -/
theorem original_compact_positive_le_parabolic (μ : Fin n → ℤ) (hμ : Antitone μ) :
    positiveRootSubalgebra (t) (D).positiveElement ≤
      (originalGradedParabolic n (signedContent μ)).comap (P).k.incl := by
  change (positiveRootSubalgebra (t) (D).positiveElement).toSubmodule ≤ _
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun η ↦ iSup_le fun hη ↦ ?_
  intro X hX
  by_cases hz : X = 0
  · subst X
    exact zero_mem _
  have hnb : rootSpace (t) (η : t → ℂ) ≠ ⊥ := by
    intro he
    exact hz (by simpa only [he, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] using hX)
  let w : Weight ℂ (t) K := ⟨η, hnb⟩
  have hne : w.IsNonZero := by
    intro he
    have heH := congrFun he (D).positiveElement
    change η (D).positiveElement = 0 at heH
    simp [heH] at hη
  let α : (t).root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  let p := originalNativeCompactRootPair n α
  have hij : p.val.1 < p.val.2 :=
    (originalNativeCompactPositiveElement_positive_iff n α).mp hη
  have he : (η : t → ℂ) = fun H ↦ (F) H.val p.val.1 p.val.1 -
      (F) H.val p.val.2 p.val.2 := funext p.property.2
  rw [he] at hX
  obtain ⟨z, hz⟩ := (originalNativeCompact_rootSpace_iff n p.val.1 p.val.2 p.property.1 X).mp hX
  have hfull := compact_matrix_line_full_root n p.val.1 p.val.2 z X hz
  let ηfull := originalFullRootFunctional n (.inl p.val.1) (.inl p.val.2)
  have hgrade : 0 ≤ (ηfull (originalNativeFullCartanParameter n (signedContent μ))).re := by
    change 0 ≤ ((originalNativeFullCartanCoordinates n
      (originalNativeFullCartanParameter n (signedContent μ))) p.val.1 -
        (originalNativeFullCartanCoordinates n
          (originalNativeFullCartanParameter n (signedContent μ))) p.val.2).re
    rw [originalNativeFullCartanCoordinates_parameter]
    change 0 ≤ signedContent μ p.val.1 - signedContent μ p.val.2
    exact sub_nonneg.mpr (signedContent_antitone μ hμ hij.le)
  change X.val ∈ originalGradedParabolic n (signedContent μ)
  exact LieSubmodule.mem_iSup_of_mem ηfull (LieSubmodule.mem_iSup_of_mem hgrade hfull)

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => originalContentParabolic n μ hμ hc

/-- Every algebraic character of the actual original Levi has zero
differential on the positive compact tangent directions. -/
theorem originalLeviCharacter_positive_eq_zero (χ : PairCharacter (Q).leviPair)
    (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ]
      compactLeviCoordinateAlgebra n (signedContent μ)))
    (hY : (Q).ambientPair.inclusion Y ∈
      (positiveRootSubalgebra (t) (D).positiveElement).map (P).k.incl) :
    χ.differential ((Q).leviPair.inclusion Y) = 0 := by
  let qK := (originalGradedParabolic n (signedContent μ)).comap (P).k.incl
  let incl : qK →ₗ⁅ℂ⁆ (Q).q :=
    { toFun X := ⟨X.val.val, X.property⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl
      map_lie' := Subtype.ext rfl }
  let ψ := χ.differential.comp ((Q).projection.comp incl)
  have hH : ((D).positiveElement : K) ∈ qK := by
    apply originalGradedLevi_le_parabolic n (signedContent μ)
    exact originalFullCartan_le_gradedLevi n (signedContent μ)
      (originalNativeCompactToFullCartan n (D).positiveElement).property
  have hpos := original_compact_positive_le_parabolic n μ hμ
  obtain ⟨X, hX, he⟩ := hY
  have hz := lieCharacter_positiveRootSubalgebra_eq_zero (t) qK (D).positiveElement
    hH ψ hpos ⟨X, hX⟩
  have hXY : incl ⟨X, hpos hX⟩ = LieSubalgebra.inclusion (Q).levi_le_parabolic
      ((Q).leviPair.inclusion Y) := by
    apply Subtype.ext
    exact he.trans (DFunLike.congr_fun (Q).levi_inclusion Y).symm
  change χ.differential ((Q).projection (incl ⟨X, hpos hX⟩)) = 0 at hz
  rw [hXY, (Q).projection_levis] at hz
  exact hz

end ClassicalFPP.SectionFour
