import ClassicalFPP.SectionSixNilradical

/-! Vanishing of the residual infinitesimal determinant weight on the
actual noncompact orthogonal nilradical. -/

noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Reflection of exactly the zero-grading paired coordinates. -/
def residualReflection (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) : J ≃ J := by
  let f := fun i ↦ if a i = 0 then opp i else i
  have hf : Function.Involutive f := by
    intro i
    by_cases hi : a i = 0
    · have hi' : a (opp i) = 0 := by rw [ha, hi, neg_zero]
      simpa only [f, if_pos hi, if_pos hi'] using ho i
    · simp only [f, if_neg hi]
  exact ⟨f, f, hf, hf⟩

theorem residualReflection_apply (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) (i : J) :
    residualReflection opp ho a ha i = if a i = 0 then opp i else i := rfl

theorem residualReflection_self (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) (i : J) :
    residualReflection opp ho a ha (residualReflection opp ho a ha i) = i :=
  (residualReflection opp ho a ha).left_inv i

theorem residualReflection_opp (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) (i : J) :
    residualReflection opp ho a ha (opp i) = opp (residualReflection opp ho a ha i) := by
  by_cases hi : a i = 0
  · have hi' : a (opp i) = 0 := by rw [ha, hi, neg_zero]
    simp only [residualReflection_apply, if_pos hi, if_pos hi']
  · have hi' : a (opp i) ≠ 0 := by rw [ha]; exact neg_ne_zero.mpr hi
    simp only [residualReflection_apply, if_neg hi, if_neg hi']

theorem residualReflection_grading (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i) (i : J) :
    a (residualReflection opp ho a ha i) = a i := by
  rw [residualReflection_apply]
  split_ifs with hi
  · rw [ha, hi, neg_zero]
  · rfl

theorem residualReflection_color (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i)
    (c : J → Bool) (hc : ∀ i, c (opp i) = c i) (i : J) :
    c (residualReflection opp ho a ha i) = c i := by
  rw [residualReflection_apply]
  split_ifs
  · exact hc i
  · rfl

theorem residualReflection_cartan (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i)
    (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i)
    (hsupport : ∀ i, a i ≠ 0 → d i = 0) (i : J) :
    d (residualReflection opp ho a ha i) = -d i := by
  rw [residualReflection_apply]
  split_ifs with hi
  · exact hd i
  · rw [hsupport i hi, neg_zero]

def nilradicalReflectionMap (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i)
    (c : J → Bool) (hc : ∀ i, c (opp i) = c i) :
    Module.End ℂ (positiveNoncompactMatrices opp a c) where
  toFun M := ⟨fun i j ↦ M.val (residualReflection opp ho a ha i) (residualReflection opp ho a ha j), by
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · change M.val (residualReflection opp ho a ha (opp j))
        (residualReflection opp ho a ha (opp i)) =
          -M.val (residualReflection opp ho a ha i) (residualReflection opp ho a ha j)
      rw [residualReflection_opp, residualReflection_opp]
      exact M.property.1 _ _
    · change M.val (residualReflection opp ho a ha i) (residualReflection opp ho a ha j) = 0
      apply M.property.2.1
      simpa only [residualReflection_grading] using hij
    · change M.val (residualReflection opp ho a ha i) (residualReflection opp ho a ha j) = 0
      apply M.property.2.2
      simpa only [residualReflection_color opp ho a ha c hc] using hij⟩
  map_add' M N := by apply Subtype.ext; rfl
  map_smul' z M := by apply Subtype.ext; rfl

def nilradicalReflectionEquiv (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i)
    (c : J → Bool) (hc : ∀ i, c (opp i) = c i) :
    positiveNoncompactMatrices opp a c ≃ₗ[ℂ] positiveNoncompactMatrices opp a c where
  toLinearMap := nilradicalReflectionMap opp ho a ha c hc
  invFun := nilradicalReflectionMap opp ho a ha c hc
  left_inv M := by
    apply Subtype.ext
    ext i j
    change M.val (residualReflection opp ho a ha (residualReflection opp ho a ha i))
      (residualReflection opp ho a ha (residualReflection opp ho a ha j)) = M.val i j
    rw [residualReflection_self, residualReflection_self]
  right_inv M := by
    apply Subtype.ext
    ext i j
    change M.val (residualReflection opp ho a ha (residualReflection opp ho a ha i))
      (residualReflection opp ho a ha (residualReflection opp ho a ha j)) = M.val i j
    rw [residualReflection_self, residualReflection_self]

theorem nilradicalReflection_anti_commute (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i)
    (c : J → Bool) (hc : ∀ i, c (opp i) = c i)
    (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i)
    (hsupport : ∀ i, a i ≠ 0 → d i = 0) :
    (nilradicalReflectionEquiv opp ho a ha c hc).toLinearMap.comp (nilradicalCartanAction opp a c d hd) =
      (-nilradicalCartanAction opp a c d hd).comp
        (nilradicalReflectionEquiv opp ho a ha c hc).toLinearMap := by
  apply LinearMap.ext
  intro M
  apply Subtype.ext
  ext i j
  change (d (residualReflection opp ho a ha i) - d (residualReflection opp ho a ha j)) *
    M.val (residualReflection opp ho a ha i) (residualReflection opp ho a ha j) =
      -((d i - d j) * M.val (residualReflection opp ho a ha i) (residualReflection opp ho a ha j))
  rw [residualReflection_cartan opp ho a ha d hd hsupport,
    residualReflection_cartan opp ho a ha d hd hsupport]
  ring

/-- The determinant weight of the actual noncompact orthogonal
nilradical vanishes on every Cartan diagonal supported in the residual block. -/
theorem residual_determinant_weight_zero (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (ha : ∀ i, a (opp i) = -a i)
    (c : J → Bool) (hc : ∀ i, c (opp i) = c i)
    (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i)
    (hsupport : ∀ i, a i ≠ 0 → d i = 0) :
    LinearMap.trace ℂ (positiveNoncompactMatrices opp a c) (nilradicalCartanAction opp a c d hd) = 0 := by
  let R := nilradicalReflectionEquiv opp ho a ha c hc
  let A := nilradicalCartanAction opp a c d hd
  have hanti : R.toLinearMap.comp A = (-A).comp R.toLinearMap :=
    nilradicalReflection_anti_commute opp ho a ha c hc d hd hsupport
  have hconj : R.conj A = -A := by
    apply LinearMap.ext
    intro M
    have h := LinearMap.congr_fun hanti (R.symm M)
    change R (A (R.symm M)) = -(A (R (R.symm M))) at h
    change R (A (R.symm M)) = -(A M)
    simpa only [LinearEquiv.apply_symm_apply] using h
  have ht := LinearMap.trace_conj' A R
  rw [hconj] at ht
  have hneg := (LinearMap.trace ℂ (positiveNoncompactMatrices opp a c)).map_neg A
  have ht' : -LinearMap.trace ℂ (positiveNoncompactMatrices opp a c) A =
      LinearMap.trace ℂ (positiveNoncompactMatrices opp a c) A := by
    exact hneg.symm.trans ht
  have hz : (2 : ℂ) * LinearMap.trace ℂ (positiveNoncompactMatrices opp a c) A = 0 := by
    simpa only [two_mul] using (eq_neg_iff_add_eq_zero.mp ht'.symm)
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end ClassicalFPP.SectionSix
