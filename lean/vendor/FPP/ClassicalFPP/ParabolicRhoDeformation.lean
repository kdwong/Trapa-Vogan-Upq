import ClassicalFPP.ParabolicRhoShift

noncomputable section

open LieAlgebra
open scoped TensorProduct BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

universe a u

variable {A₀ B : Type a} {g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "Φ" => Q.C.h.root
local notation "R" => Q.C.rootSystem
local notation "grade" => fun α : Φ ↦ Complex.re (RootPairing.root R α Q.grading)
local notation "c" => fun β α : Φ ↦ Complex.re (RootPairing.root R α (RootPairing.coroot R β))

private theorem reflection_eval (β α : Φ) (H : Q.C.h) :
    (R).root ((R).reflectionPerm β α) H =
      (R).root α H - (R).root α ((R).coroot β) * (R).root β H := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

private theorem reflection_grade (β α : Φ) :
    grade ((R).reflectionPerm β α) = grade α - c β α * grade β := by
  change ((R).root ((R).reflectionPerm β α) Q.grading).re = _
  rw [reflection_eval Q β α, Complex.sub_re, Complex.mul_re]
  change _ - (_ - _ * (β.1 Q.grading).im) = _
  rw [Q.grading_real β, mul_zero, sub_zero]

private theorem root_coroot_value (β : Φ) : (R).root β ((R).coroot β) = 2 :=
  (R).root_coroot_two β

private theorem reflection_coroot_value (β α : Φ) :
    c β ((R).reflectionPerm β α) = -c β α := by
  have he := reflection_eval Q β α ((R).coroot β)
  rw [root_coroot_value Q] at he
  change ((R).root ((R).reflectionPerm β α) ((R).coroot β)).re = -((R).root α ((R).coroot β)).re
  rw [he, Complex.sub_re, Complex.mul_re]
  simp <;> ring

private theorem rhoU_coroot_sum (β : Φ) :
    (Q.rhoU ((R).coroot β)).re =
      (1 / 2 : ℝ) * ∑ α : Φ, if 0 < grade α then c β α else 0 := by
  classical
  unfold rhoU
  rw [LinearMap.smul_apply, smul_eq_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
    norm_num [Complex.ofReal_div], Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, LinearMap.sum_apply, Complex.re_sum, Finset.sum_filter]
  rfl

/-- The half-sum of nilradical roots is strictly positive on each nilradical coroot. -/
theorem rhoU_radical_coroot_pos (β : Q.RadicalRoot) :
    0 < (Q.rhoU ((R).coroot β.val)).re := by
  classical
  let s := (R).reflectionPerm β.val
  let f : Φ → ℝ := c β.val
  let w (α : Φ) : ℝ := if 0 < grade α then f α else 0
  have hβ : 0 < grade β.val := β.property
  have hf : f β.val = 2 := by
    change ((R).root β.val ((R).coroot β.val)).re = 2
    rw [root_coroot_value Q]
    norm_num
  have h₁ (α : Φ) : f (s α) = -f α := reflection_coroot_value Q β.val α
  have h₂ (α : Φ) : grade (s α) = grade α - f α * grade β.val :=
    reflection_grade Q β.val α
  have hnonneg (α : Φ) : 0 ≤ w α + w (s α) := by
    change (0 : ℝ) ≤ (if 0 < grade α then f α else 0) +
      (if 0 < grade (s α) then f (s α) else 0)
    by_cases hα : 0 < grade α <;> by_cases hα' : 0 < grade (s α)
    · rw [if_pos hα, if_pos hα', h₁, add_neg_cancel]
    · have hf' : 0 ≤ f α := le_of_not_gt fun h ↦ by
        have hh := mul_nonpos_of_nonpos_of_nonneg h.le hβ.le
        linarith only [h₂ α, hα, le_of_not_gt hα', hh]
      rwa [if_pos hα, if_neg hα', add_zero]
    · have hf' : f α ≤ 0 := le_of_not_gt fun h ↦ by
        have hh := mul_pos h hβ
        linarith only [h₂ α, le_of_not_gt hα, hα', hh]
      rw [if_neg hα, if_pos hα', h₁, zero_add]
      exact neg_nonneg.mpr hf'
    · rw [if_neg hα, if_neg hα', add_zero]
  have hβ' : ¬ 0 < grade (s β.val) := by rw [h₂, hf]; linarith
  have hpos : 0 < ∑ α : Φ, (w α + w (s α)) := by
    refine Finset.sum_pos' (fun α _ ↦ hnonneg α) ⟨β.val, Finset.mem_univ _, ?_⟩
    change (0 : ℝ) < (if 0 < grade β.val then f β.val else 0) +
      (if 0 < grade (s β.val) then f (s β.val) else 0)
    rw [if_pos hβ, if_neg hβ', hf, add_zero]
    norm_num
  have hperm : (∑ α : Φ, w (s α)) = ∑ α : Φ, w α :=
    Fintype.sum_equiv s (fun α ↦ w (s α)) w (congrFun rfl)
  rw [Finset.sum_add_distrib, hperm] at hpos
  rw [rhoU_coroot_sum Q β.val]
  change 0 < (1 / 2 : ℝ) * ∑ α : Φ, w α
  linarith

/-- The nilradical half-sum has zero real coroot value on every Levi root. -/
theorem rhoU_levi_coroot_real_zero (β : Φ) (hβ : grade β = 0) :
    (Q.rhoU ((R).coroot β)).re = 0 := by
  classical
  let s := (R).reflectionPerm β
  let w (α : Φ) : ℝ := if 0 < grade α then c β α else 0
  have hgrade (α : Φ) : grade (s α) = grade α := by
    rw [show grade (s α) = grade α - c β α * grade β from reflection_grade Q β α,
      hβ, mul_zero, sub_zero]
  have hneg (α : Φ) : w (s α) = -w α := by
    simp only [w, hgrade, show c β (s α) = -c β α from reflection_coroot_value Q β α]
    split <;> simp
  have he : (∑ α : Φ, w (s α)) = ∑ α : Φ, w α :=
    Fintype.sum_equiv s (fun α ↦ w (s α)) w (congrFun rfl)
  simp only [hneg, Finset.sum_neg_distrib] at he
  rw [rhoU_coroot_sum Q β]
  change (1 / 2 : ℝ) * ∑ α : Φ, w α = 0
  linarith

/-- The shift by a positive multiple of the nilradical half-sum takes every
weakly good Cartan parameter into the good range. -/
theorem goodRange_add_rhoU (lam : Module.Dual ℂ Q.C.h)
    (h : InWeaklyGoodRange (Q.shiftedPairing lam)) {t : ℝ} (ht : 0 < t) :
    ∀ β, 0 < Q.shiftedPairing (lam + (t : ℂ) • Q.rhoU) β := by
  intro β
  have he : Q.shiftedPairing (lam + (t : ℂ) • Q.rhoU) β =
      Q.shiftedPairing lam β + t * (Q.rhoU ((R).coroot β.val)).re := by
    simp only [shiftedPairing, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (h β) (mul_pos ht (Q.rhoU_radical_coroot_pos β))

end ClassicalFPP.ProperThetaStableParabolic
