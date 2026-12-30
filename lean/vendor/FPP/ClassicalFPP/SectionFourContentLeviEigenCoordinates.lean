import ClassicalFPP.SectionFourContentLeviDefining
import ClassicalFPP.SectionFourOriginalContentFactor

noncomputable section
open Matrix LieAlgebra
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem scalar_rotation_eigen_support {a b : ℂ} (ha : a ≠ 0)
    (hab : b ^ 2 ≠ a ^ 2) {x y : ℂ}
    (h₁ : -b * y = a * Complex.I * x) (h₂ : b * x = a * Complex.I * y) :
    x = 0 ∧ y = 0 := by
  have hs : (b ^ 2 - a ^ 2) * x = 0 := by
    linear_combination b * h₂ - a * Complex.I * h₁ - a ^ 2 * x * Complex.I_sq
  have hx : x = 0 := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hab)
  refine ⟨hx, ?_⟩
  have hy : (a * Complex.I) * y = 0 := by rw [← h₂, hx, mul_zero]
  exact (mul_eq_zero.mp hy).resolve_left (mul_ne_zero ha Complex.I_ne_zero)

variable (n : ℕ) (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)

abbrev ContentLeviLevelAxes := {i : Fin n // |c i| = a}

local notation "E" => originalContentLeviEigenModule n c ((a : ℂ) * Complex.I)

private theorem rotation_support (ha : 0 < a)
    (v : Fin n ⊕ Fin n → ℂ) (hv : originalCompactRotation n c v = ((a : ℂ) * Complex.I) • v)
    (i : Fin n) (hi : |c i| ≠ a) : v (.inl i) = 0 ∧ v (.inr i) = 0 := by
  have h₁ := congrFun hv (.inl i)
  have h₂ := congrFun hv (.inr i)
  rw [originalCompactRotation_inl] at h₁
  rw [originalCompactRotation_inr] at h₂
  have hab : c i ^ 2 ≠ a ^ 2 := by
    intro h
    apply hi
    simpa only [sq_eq_sq_iff_abs_eq_abs, abs_of_pos ha] using h
  exact scalar_rotation_eigen_support (by exact_mod_cast ne_of_gt ha)
    (by exact_mod_cast hab) h₁ h₂

include ha in
/-- An eigenvector at a positive level vanishes on every other level. -/
theorem originalContentLeviEigen_support (v : (E).V) (i : Fin n)
    (hi : |c i| ≠ a) : v.val (.inl i) = 0 ∧ v.val (.inr i) = 0 :=
  rotation_support n c a ha v.val
    ((mem_originalContentLeviEigenspace n c ((a : ℂ) * Complex.I) v.val).mp v.property) i hi

private def contentLevelExtend : (ContentLeviLevelAxes n c a → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun x i := if h : |c i| = a then x ⟨i, h⟩ else 0
  map_add' x y := by ext i; by_cases h : |c i| = a <;> simp [h]
  map_smul' z x := by ext i; by_cases h : |c i| = a <;> simp [h]

private theorem contentLevelExtend_axis (x : ContentLeviLevelAxes n c a → ℂ)
    (i : ContentLeviLevelAxes n c a) :
    contentLevelExtend n c a x i.val = x i := by
  simp [contentLevelExtend, i.property]

private theorem contentLevelExtend_off (x : ContentLeviLevelAxes n c a → ℂ)
    (i : Fin n) (hi : |c i| ≠ a) :
    contentLevelExtend n c a x i = 0 := by
  simp [contentLevelExtend, hi]

include ha in
private theorem contentLevelEmbedding_eigen (x : ContentLeviLevelAxes n c a → ℂ) :
    originalCompactRotation n c
        (signedRotationEigenEmbedding n (fun i ↦ c i / a) (contentLevelExtend n c a x)) =
      ((a : ℂ) * Complex.I) •
        signedRotationEigenEmbedding n (fun i ↦ c i / a) (contentLevelExtend n c a x) := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hc (i : Fin n) : c i = a * (c i / a) := by field_simp [ne_of_gt ha]
  have hcC (i : Fin n) : (c i : ℂ) = (a : ℂ) * ((c i / a : ℝ) : ℂ) := by
    exact_mod_cast hc i
  change (originalCompactRotation n c
    (signedRotationEigenEmbedding n (fun i ↦ c i / a) (contentLevelExtend n c a x)) :
      Fin n ⊕ Fin n → ℂ) = _
  funext k
  rcases k with i | i
  · rw [originalCompactRotation_inl]
    change -(c i : ℂ) * (-(Complex.I * ((c i / a : ℝ) : ℂ)) *
      contentLevelExtend n c a x i) =
        ((a : ℂ) * Complex.I) * contentLevelExtend n c a x i
    by_cases hi : |c i| = a
    · have he : (((c i / a : ℝ) : ℂ)) * (((c i / a : ℝ) : ℂ)) = 1 := by
        rcases abs_eq_abs.mp (hi.trans (abs_of_pos ha).symm) with h | h
        · simp [h, ne_of_gt ha]
        · simp [h, ne_of_gt ha]
      rw [hcC]
      calc
        _ = (a : ℂ) * Complex.I * contentLevelExtend n c a x i *
            ((((c i / a : ℝ) : ℂ)) * (((c i / a : ℝ) : ℂ))) := by ring
        _ = _ := by rw [he, mul_one]
    · rw [contentLevelExtend_off n c a x i hi]
      simp
  · rw [originalCompactRotation_inr]
    change (c i : ℂ) * contentLevelExtend n c a x i =
      ((a : ℂ) * Complex.I) * (-(Complex.I * ((c i / a : ℝ) : ℂ)) *
        contentLevelExtend n c a x i)
    rw [hcC]
    calc
      _ = -((a : ℂ) * (((c i / a : ℝ) : ℂ) * contentLevelExtend n c a x i)) *
          (Complex.I * Complex.I) := by rw [Complex.I_mul_I]; ring
      _ = _ := by ring

private def coordinateEquiv
    (K : Submodule ℂ (Fin n ⊕ Fin n → ℂ))
    (hK : ∀ v, v ∈ K ↔ originalCompactRotation n c v = ((a : ℂ) * Complex.I) • v) :
    (ContentLeviLevelAxes n c a → ℂ) ≃ₗ[ℂ] K where
  toFun x := ⟨signedRotationEigenEmbedding n (fun i ↦ c i / a) (contentLevelExtend n c a x),
    (hK _).mpr (contentLevelEmbedding_eigen n c a ha x)⟩
  invFun v i := v.val (.inl i.val)
  left_inv x := funext fun i ↦ contentLevelExtend_axis n c a x i
  right_inv v := by
    apply Subtype.ext
    let v₀ : Fin n ⊕ Fin n → ℂ := v.val
    have htop (i : Fin n) :
        contentLevelExtend n c a (fun j ↦ v₀ (.inl j.val)) i = v₀ (.inl i) := by
      by_cases hi : |c i| = a
      · simp [contentLevelExtend, hi]
      · rw [contentLevelExtend_off n c a _ i hi]
        exact (rotation_support n c a ha v₀ ((hK v₀).mp v.property) i hi).1.symm
    change (signedRotationEigenEmbedding n (fun i ↦ c i / a)
      (contentLevelExtend n c a (fun j ↦ v₀ (.inl j.val))) :
        Fin n ⊕ Fin n → ℂ) = v₀
    funext k
    rcases k with i | i
    · exact htop i
    · change -(Complex.I * ((c i / a : ℝ) : ℂ)) *
        contentLevelExtend n c a (fun j ↦ v₀ (.inl j.val)) i = v₀ (.inr i)
      rw [htop]
      exact (originalRotationEigen_lower n c (fun j ↦ c j / a) a (ne_of_gt ha)
        (fun j ↦ by field_simp [ne_of_gt ha]) v.val
        ((hK _).mp v.property) i).symm
  map_add' x y := by
    apply Subtype.ext
    change signedRotationEigenEmbedding n (fun i ↦ c i / a) (contentLevelExtend n c a (x + y)) =
      signedRotationEigenEmbedding n (fun i ↦ c i / a) (contentLevelExtend n c a x) +
        signedRotationEigenEmbedding n (fun i ↦ c i / a) (contentLevelExtend n c a y)
    rw [map_add, map_add]
  map_smul' z x := by
    apply Subtype.ext
    change signedRotationEigenEmbedding n (fun i ↦ c i / a) (contentLevelExtend n c a (z • x)) =
      z • signedRotationEigenEmbedding n (fun i ↦ c i / a) (contentLevelExtend n c a x)
    rw [map_smul, map_smul]

/-- The full original eigenspace has exactly the coordinates at its
absolute-content level, even in the presence of other or zero levels. -/
def originalContentLeviEigenEquiv :
    (ContentLeviLevelAxes n c a → ℂ) ≃ₗ[ℂ] (E).V :=
  letI := (originalCompactLeviDefiningGKModule n c).coaction
  coordinateEquiv n c a ha
    (LinearMap.ker (originalRotationEigenHom n c (compactLeviComplexAlgebraicPointsSeparate n c)
      ((a : ℂ) * Complex.I)).toLinearMap)
    (mem_originalContentLeviEigenspace n c ((a : ℂ) * Complex.I))

theorem originalContentLeviEigenEquiv_top (x : ContentLeviLevelAxes n c a → ℂ) (i : Fin n) :
    (originalContentLeviEigenEquiv n c a ha x).val (.inl i) =
      if h : |c i| = a then x ⟨i, h⟩ else 0 := rfl

theorem originalContentLeviEigenEquiv_lower (x : ContentLeviLevelAxes n c a → ℂ) (i : Fin n) :
    (originalContentLeviEigenEquiv n c a ha x).val (.inr i) =
      -(Complex.I * ((c i / a : ℝ) : ℂ)) *
        (originalContentLeviEigenEquiv n c a ha x).val (.inl i) := rfl

theorem originalContentLeviEigenEquiv_symm (v : (E).V) (i : ContentLeviLevelAxes n c a) :
    (originalContentLeviEigenEquiv n c a ha).symm v i = v.val (.inl i.val) := rfl

include ha in
theorem originalContentLeviEigen_finrank :
    Module.finrank ℂ (E).V = Fintype.card (ContentLeviLevelAxes n c a) := by
  rw [← (originalContentLeviEigenEquiv n c a ha).finrank_eq]
  simp

variable {n} (μ : Fin n → ℤ) (t : OriginalContentLevels μ)

/-- The actual full-Levi native defining module has the required unitary
dimension at each positive content. -/
theorem originalContentLeviNative_finrank :
    Module.finrank ℂ (originalContentLeviNativeModule n (signedContent μ) t.val).V =
      originalContentPositiveRank μ t + originalContentNegativeRank μ t := by
  change Module.finrank ℂ (Module.Dual ℂ
    (originalContentLeviEigenModule n (signedContent μ) ((t.val : ℂ) * Complex.I)).V) = _
  rw [Subspace.dual_finrank_eq, originalContentLeviEigen_finrank n (signedContent μ) t.val
    (originalContentLevel_positive μ t)]
  exact (Fintype.card_congr (originalContentFactorEquiv μ t)).symm.trans (by simp)

end ClassicalFPP.SectionFour
