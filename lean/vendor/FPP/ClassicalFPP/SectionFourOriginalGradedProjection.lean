import ClassicalFPP.SectionFourOriginalGradedLevi

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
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
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "𝔱" => originalNativeFullCartan n
local notation "W" => Module.Dual ℂ 𝔱

def originalNonzeroGradeSubmodule (c : Fin n → ℝ) : Submodule ℂ g :=
  ⨆ χ : W, ⨆ (_ : (χ (originalNativeFullCartanParameter n c)).re ≠ 0),
    (rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule

theorem originalGradedLevi_isCompl_nonzero (c : Fin n → ℝ) :
    IsCompl (originalGradedLevi n c).toSubmodule (originalNonzeroGradeSubmodule n c) := by
  have hi : iSupIndep (fun χ : W ↦ (rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr
      ((iSupIndep_genWeightSpace ℂ 𝔱 g).comp DFunLike.coe_injective)
  constructor
  · rw [originalGradedLevi_zero_root_sum, originalNonzeroGradeSubmodule]
    exact hi.disjoint_biSup_biSup (Set.disjoint_left.mpr fun χ hz hn ↦ hn hz)
  · rw [codisjoint_iff]
    apply top_unique
    have ht := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ 𝔱 g)
    simp only [LieSubmodule.top_toSubmodule] at ht
    rw [← ht, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ ?_
    by_cases hz : (χ (originalNativeFullCartanParameter n c)).re = 0
    · apply le_sup_of_le_left
      rw [originalGradedLevi_zero_root_sum]
      exact le_iSup_of_le χ.toLinear (le_iSup_of_le hz le_rfl)
    · apply le_sup_of_le_right
      exact le_iSup_of_le χ.toLinear (le_iSup_of_le hz le_rfl)

theorem originalGradedRadical_le_nonzero (c : Fin n → ℝ) :
    (originalGradedRadical n c).toSubmodule ≤ originalNonzeroGradeSubmodule n c := by
  change (⨆ χ : W, ⨆ (_ : 0 < (χ (originalNativeFullCartanParameter n c)).re),
    rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule ≤ _
  simp only [LieSubmodule.iSup_toSubmodule]
  exact iSup_le fun χ ↦ iSup_le fun hχ ↦
    le_iSup_of_le χ (le_iSup_of_le (ne_of_gt hχ) le_rfl)

theorem originalGradedRadical_le_parabolic (c : Fin n → ℝ) :
    originalGradedRadical n c ≤ originalGradedParabolic n c := by
  change (originalGradedRadical n c).toSubmodule ≤ (originalGradedParabolic n c).toSubmodule
  rw [originalGradedParabolic_levi_sup_radical]
  exact le_sup_right

/-- The positive radical is stable under brackets with the actual
nonnegative original parabolic. -/
theorem originalGradedParabolic_lie_radical (c : Fin n → ℝ) {X Y : g}
    (hX : X ∈ originalGradedParabolic n c) (hY : Y ∈ originalGradedRadical n c) :
    ⁅X, Y⁆ ∈ originalGradedRadical n c := by
  let U : LieSubmodule ℂ 𝔱 g :=
    ⨆ χ : W, ⨆ (_ : 0 < (χ (originalNativeFullCartanParameter n c)).re),
      rootSpace (𝔱) (χ : 𝔱 → ℂ)
  change X ∈ ⨆ χ : W, ⨆ (_ : 0 ≤ (χ (originalNativeFullCartanParameter n c)).re),
    rootSpace (𝔱) (χ : 𝔱 → ℂ) at hX
  change Y ∈ ⨆ χ : W, ⨆ (_ : 0 < (χ (originalNativeFullCartanParameter n c)).re),
    rootSpace (𝔱) (χ : 𝔱 → ℂ) at hY
  change ⁅X, Y⁆ ∈ U
  induction hX using LieSubmodule.iSup_induction' with
  | zero => simp
  | add X Z _ _ hX hZ => rw [add_lie]; exact add_mem hX hZ
  | mem χ X hX =>
    by_cases hχ : 0 ≤ (χ (originalNativeFullCartanParameter n c)).re
    · have hxr : X ∈ rootSpace (𝔱) (χ : 𝔱 → ℂ) := by simpa [hχ] using hX
      induction hY using LieSubmodule.iSup_induction' with
      | zero =>
        have he : ⁅X, (0 : g)⁆ = 0 := lie_zero X
        exact he.symm ▸ U.zero_mem
      | add Y Z _ _ hY hZ => exact (lie_add X Y Z).symm ▸ add_mem hY hZ
      | mem ψ Y hY =>
        by_cases hψ : 0 < (ψ (originalNativeFullCartanParameter n c)).re
        · have hyr : Y ∈ rootSpace (𝔱) (ψ : 𝔱 → ℂ) := by simpa [hψ] using hY
          apply LieSubmodule.mem_iSup_of_mem (χ + ψ)
          apply LieSubmodule.mem_iSup_of_mem
            (show 0 < ((χ + ψ) (originalNativeFullCartanParameter n c)).re from by
              simpa only [LinearMap.add_apply, Complex.add_re] using add_pos_of_nonneg_of_pos hχ hψ)
          exact LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hxr hyr
        · have hy0 : Y = 0 := by simpa [hψ] using hY
          have he : ⁅X, Y⁆ = 0 :=
            (congrArg (fun Z : g ↦ ⁅X, Z⁆) hy0).trans (lie_zero X)
          exact he.symm ▸ U.zero_mem
    · have hx0 : X = 0 := by simpa [hχ] using hX
      simp [hx0]

def originalGradedLeviLinear (c : Fin n → ℝ) : g →ₗ[ℂ] originalGradedLevi n c :=
  (originalGradedLevi n c).toSubmodule.projectionOnto (originalNonzeroGradeSubmodule n c)
    (originalGradedLevi_isCompl_nonzero n c)

theorem originalGradedLeviLinear_left (c : Fin n → ℝ) (X : originalGradedLevi n c) :
    originalGradedLeviLinear n c (X : g) = X :=
  Submodule.projectionOnto_apply_left _ _

theorem originalGradedLeviLinear_radical (c : Fin n → ℝ) (Y : originalGradedRadical n c) :
    originalGradedLeviLinear n c (Y : g) = 0 :=
  Submodule.projectionOnto_apply_of_mem_right _ (originalGradedRadical_le_nonzero n c Y.property)

/-- The projection to the zero part of any original grading commutes
with the adjoint action of the original full Cartan. -/
theorem originalGradedLeviLinear_cartan (c : Fin n → ℝ) (H : 𝔱) (x : g) :
    originalGradedLeviLinear n c ⁅H.val, x⁆ =
      ⁅LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c) H,
        originalGradedLeviLinear n c x⁆ := by
  let r := originalGradedLeviLinear n c
  let j := LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c)
  let S : LieSubmodule ℂ 𝔱 g := ⨆ χ : LieModule.Weight ℂ 𝔱 g, genWeightSpace g χ
  have hS : S = ⊤ := LieModule.iSup_genWeightSpace_eq_top' ℂ 𝔱 g
  have hx : x ∈ S := hS.symm ▸ LieSubmodule.mem_top x
  change r ⁅H.val, x⁆ = ⁅j H, r x⁆
  induction hx using LieSubmodule.iSup_induction' with
  | zero =>
    rw [show ⁅H.val, (0 : g)⁆ = 0 from lie_zero H.val, map_zero, lie_zero]
  | add x y _ _ hx hy =>
    rw [show ⁅H.val, x + y⁆ = ⁅H.val, x⁆ + ⁅H.val, y⁆ from lie_add H.val x y]
    rw [map_add, map_add, hx, hy, lie_add]
  | mem ψ x hx =>
    let χ : W := ψ.toLinear
    change x ∈ rootSpace 𝔱 (χ : 𝔱 → ℂ) at hx
    have he : ⁅H.val, x⁆ = χ H • x :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hx H
    by_cases hz : (χ (originalNativeFullCartanParameter n c)).re = 0
    · have hL : x ∈ originalGradedLevi n c := by
        change x ∈ (originalGradedLevi n c).toSubmodule
        rw [originalGradedLevi_zero_root_sum]
        exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hz hx)
      have hr : r x = ⟨x, hL⟩ := originalGradedLeviLinear_left n c ⟨x, hL⟩
      rw [he, map_smul, hr]
      exact Subtype.ext he.symm
    · have hn : x ∈ originalNonzeroGradeSubmodule n c :=
        Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hz hx)
      have hr : r x = 0 := Submodule.projectionOnto_apply_of_mem_right _ hn
      rw [he, map_smul, hr, smul_zero, lie_zero]

theorem originalGradedParabolic_exists_split (c : Fin n → ℝ) (x : originalGradedParabolic n c) :
    ∃ (X : originalGradedLevi n c) (A : originalGradedRadical n c), (x : g) = (X : g) + (A : g) := by
  have hx : (x : g) ∈ (originalGradedLevi n c).toSubmodule ⊔
      (originalGradedRadical n c).toSubmodule := by
    rw [← originalGradedParabolic_levi_sup_radical]
    exact x.property
  obtain ⟨X, hX, A, hA, he⟩ := Submodule.mem_sup.mp hx
  exact ⟨⟨X, hX⟩, ⟨A, hA⟩, he.symm⟩

theorem originalGradedLeviLinear_split (c : Fin n → ℝ) (x : g)
    (X : originalGradedLevi n c) (A : originalGradedRadical n c)
    (he : x = (X : g) + (A : g)) : originalGradedLeviLinear n c x = X := by
  rw [he, map_add, originalGradedLeviLinear_left, originalGradedLeviLinear_radical, add_zero]

private def originalGradedRadicalBracket (c : Fin n → ℝ)
    (X Y : originalGradedLevi n c) (A B : originalGradedRadical n c) : originalGradedRadical n c := by
  refine ⟨⁅(X : g), (B : g)⁆ + ⁅(A : g), (Y : g)⁆ + ⁅(A : g), (B : g)⁆, ?_⟩
  apply (originalGradedRadical n c).add_mem
  · apply (originalGradedRadical n c).add_mem
    · exact originalGradedParabolic_lie_radical n c
        (originalGradedLevi_le_parabolic n c X.property) B.property
    · rw [← lie_skew]
      exact (originalGradedRadical n c).neg_mem
        (originalGradedParabolic_lie_radical n c
          (originalGradedLevi_le_parabolic n c Y.property) A.property)
  · exact (originalGradedRadical n c).lie_mem A.property B.property

private theorem original_graded_bracket_split (c : Fin n → ℝ)
    (X Y : originalGradedLevi n c) (A B : originalGradedRadical n c) :
    ⁅(X : g) + (A : g), (Y : g) + (B : g)⁆ =
      ((⁅X, Y⁆ : originalGradedLevi n c) : g) + (originalGradedRadicalBracket n c X Y A B : g) := by
  change _ = ⁅(X : g), (Y : g)⁆ +
    (⁅(X : g), (B : g)⁆ + ⁅(A : g), (Y : g)⁆ + ⁅(A : g), (B : g)⁆)
  simp only [add_lie, lie_add]
  abel

/-- The retraction to the actual original rotation Levi is a Lie
homomorphism on the actual nonnegative parabolic. -/
def originalGradedLeviProjection (c : Fin n → ℝ) :
    originalGradedParabolic n c →ₗ⁅ℂ⁆ originalGradedLevi n c where
  toLinearMap := (originalGradedLeviLinear n c).comp (originalGradedParabolic n c).incl.toLinearMap
  map_lie' := by
    intro x y
    obtain ⟨X, A, hx⟩ := originalGradedParabolic_exists_split n c x
    obtain ⟨Y, B, hy⟩ := originalGradedParabolic_exists_split n c y
    have he : ((⁅x, y⁆ : originalGradedParabolic n c) : g) =
        ((⁅X, Y⁆ : originalGradedLevi n c) : g) + (originalGradedRadicalBracket n c X Y A B : g) := by
      change ⁅(x : g), (y : g)⁆ = _
      rw [hx, hy, original_graded_bracket_split]
    change originalGradedLeviLinear n c ((⁅x, y⁆ : originalGradedParabolic n c) : g) =
      ⁅originalGradedLeviLinear n c (x : g), originalGradedLeviLinear n c (y : g)⁆
    exact (originalGradedLeviLinear_split n c _ ⁅X, Y⁆ _ he).trans
      (congrArg₂ (fun a b : originalGradedLevi n c ↦ ⁅a, b⁆)
        (originalGradedLeviLinear_split n c _ X A hx)
        (originalGradedLeviLinear_split n c _ Y B hy)).symm

theorem originalGradedLeviProjection_levis (c : Fin n → ℝ) (X : originalGradedLevi n c) :
    originalGradedLeviProjection n c
      (LieSubalgebra.inclusion (originalGradedLevi_le_parabolic n c) X) = X :=
  originalGradedLeviLinear_left n c X

theorem originalGradedLeviProjection_kernel (c : Fin n → ℝ) (x : originalGradedParabolic n c) :
    originalGradedLeviProjection n c x = 0 ↔ (x : g) ∈ originalGradedRadical n c := by
  constructor
  · intro hx0
    obtain ⟨X, A, hx⟩ := originalGradedParabolic_exists_split n c x
    have hX : X = 0 := (originalGradedLeviLinear_split n c _ X A hx).symm.trans hx0
    have he : (x : g) = (A : g) := by simpa only [hX, ZeroMemClass.coe_zero, zero_add] using hx
    exact he.symm ▸ A.property
  · intro hx
    exact originalGradedLeviLinear_radical n c ⟨(x : g), hx⟩

end ClassicalFPP.SectionFour
