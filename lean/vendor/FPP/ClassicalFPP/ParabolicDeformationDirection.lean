import ClassicalFPP.WeaklyGoodRealization
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe a u

variable {A₀ B : Type a} {g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

/-- The Cartan functional dual to the parabolic grading under the Killing form. -/
def deformationDirection : Module.Dual ℂ Q.C.h :=
  Q.C.rootSystem.CorootForm Q.grading

private theorem corootPairing_im (α β : Q.C.h.root) : (Q.C.rootSystem.root α (Q.C.rootSystem.coroot β)).im = 0 := by
  change (α.1 (IsKilling.coroot β.1)).im = 0
  rw [IsKilling.apply_coroot_eq_cast]
  simp

private theorem corootLength_re_pos (β : Q.C.h.root) :
    0 < (Q.C.rootSystem.CorootForm (Q.C.rootSystem.coroot β) (Q.C.rootSystem.coroot β)).re := by
  classical
  rw [RootPairing.corootForm_apply_apply, Complex.re_sum]
  have him (α : Q.C.h.root) : (Q.C.rootSystem.root' α (Q.C.rootSystem.coroot β)).im = 0 :=
    corootPairing_im Q α β
  simp only [Complex.mul_re, him, mul_zero, sub_zero]
  refine Finset.sum_pos' (fun α _ ↦ mul_self_nonneg _) ⟨β, Finset.mem_univ _, ?_⟩
  have h : Q.C.rootSystem.root' β (Q.C.rootSystem.coroot β) = 2 := Q.C.rootSystem.root_coroot_two β
  rw [h]
  norm_num

/-- The coroot value of the deformation direction is a positive multiple of the root
value of the grading element. -/
theorem deformationDirection_coroot (β : Q.C.h.root) :
    Q.deformationDirection (Q.C.rootSystem.coroot β) =
      (1 / 2 : ℂ) * Q.C.rootSystem.CorootForm (Q.C.rootSystem.coroot β) (Q.C.rootSystem.coroot β) * Q.C.rootSystem.root β Q.grading := by
  have h := LinearMap.congr_fun (Q.C.rootSystem.corootForm_self_smul_root β) Q.grading
  have e := LinearMap.congr_fun (Q.C.rootSystem.toLinearMap_apply_CoPolarization (Q.C.rootSystem.coroot β)) Q.grading
  change Q.C.rootSystem.CoPolarization (Q.C.rootSystem.coroot β) Q.grading = Q.C.rootSystem.CorootForm (Q.C.rootSystem.coroot β) Q.grading at e
  simp only [LinearMap.smul_apply, smul_eq_mul, two_nsmul, LinearMap.add_apply] at h
  have hsym :
      Q.C.rootSystem.CorootForm (Q.C.rootSystem.coroot β) Q.grading =
        Q.C.rootSystem.CorootForm Q.grading (Q.C.rootSystem.coroot β) := by
    simp only [RootPairing.corootForm_apply_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [e, hsym] at h
  change Q.C.rootSystem.CorootForm Q.grading (Q.C.rootSystem.coroot β) = _
  linear_combination -(1 / 2 : ℂ) * h

/-- The direction vanishes on the coroots of the Levi. -/
theorem deformationDirection_levi (β : Q.C.h.root) (h : (β.1 Q.grading).re = 0) :
    Q.deformationDirection (Q.C.rootSystem.coroot β) = 0 := by
  have hz : Q.C.rootSystem.root β Q.grading = 0 := Complex.ext h (Q.grading_real β)
  rw [Q.deformationDirection_coroot, hz, mul_zero]

/-- The direction is strictly positive on each radical coroot. -/
theorem deformationDirection_radical (β : Q.RadicalRoot) :
    0 < (Q.deformationDirection (Q.C.rootSystem.coroot β.val)).re := by
  rw [Q.deformationDirection_coroot, Complex.mul_re]
  have him : (Q.C.rootSystem.root β.val Q.grading).im = 0 := Q.grading_real β.val
  rw [him, mul_zero, sub_zero, Complex.mul_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div],
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (mul_pos (by norm_num) (corootLength_re_pos Q β.val)) β.property

/-- Every positive shift in the grading direction takes a weakly good parameter
into the good range. -/
theorem goodRange_add_deformation (lam : Module.Dual ℂ Q.C.h)
    (h : InWeaklyGoodRange (Q.shiftedPairing lam)) {t : ℝ} (ht : 0 < t) :
    ∀ β, 0 < Q.shiftedPairing (lam + (t : ℂ) • Q.deformationDirection) β := by
  intro β
  have he : Q.shiftedPairing (lam + (t : ℂ) • Q.deformationDirection) β =
      Q.shiftedPairing lam β + t * (Q.deformationDirection (Q.C.rootSystem.coroot β.val)).re := by
    simp only [shiftedPairing, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (h β) (mul_pos ht (Q.deformationDirection_radical β))

local notation "gC" => ℂ ⊗[ℝ] g₀

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The parabolic grading element centralizes the Levi algebra. -/
theorem grading_centralizes_levi (X : Q.l) : ⁅(Q.grading : gC), (X : gC)⁆ = 0 := by
  let ad : gC →ₗ[ℂ] gC := LieAlgebra.ad ℂ gC (Q.grading : gC)
  have h : Q.l.toSubmodule ≤ LinearMap.ker ad := by
    rw [Q.levi_space, sup_le_iff]
    refine ⟨?_, iSup_le fun β ↦ iSup_le fun hz ↦ ?_⟩
    · intro x hx
      exact LinearMap.mem_ker.mpr (congrArg Subtype.val
        (LieModule.IsTrivial.trivial Q.grading (⟨x, hx⟩ : Q.C.h)))
    · intro x hx
      have hh : β.1 Q.grading = 0 := Complex.ext hz (Q.grading_real β)
      apply LinearMap.mem_ker.mpr
      change ⁅(Q.grading : gC), x⁆ = 0
      have hb := IsKilling.lie_eq_smul_of_mem_rootSpace hx Q.grading
      change ⁅(Q.grading : gC), x⁆ = β.1 Q.grading • x at hb
      rw [hb, hh, zero_smul]
  exact h X.property

/-- The Killing-form functional of the grading element defines a character of the Levi Lie algebra. -/
def leviDeformationCharacter : Q.l →ₗ⁅ℂ⁆ ℂ :=
  { ((killingForm ℂ gC) (Q.grading : gC)).comp Q.l.incl.toLinearMap with
    map_lie' := by
      intro X Y
      have e := LieModule.traceForm_apply_lie_apply ℂ gC gC (Q.grading : gC) (X : gC) (Y : gC)
      rw [grading_centralizes_levi Q X, map_zero, LinearMap.zero_apply] at e
      change killingForm ℂ gC (Q.grading : gC) ⁅(X : gC), (Y : gC)⁆ = _
      rw [show killingForm ℂ gC (Q.grading : gC) ⁅(X : gC), (Y : gC)⁆ = 0 from e.symm]
      exact (sub_eq_zero.mpr (mul_comm _ _)).symm }

/-- Restricting the Levi character to the Cartan gives the good-range deformation direction. -/
theorem leviDeformationCharacter_restrict (X : Q.C.h) :
    Q.leviDeformationCharacter (LieSubalgebra.inclusion Q.cartan_le_levi X) = Q.deformationDirection X := by
  unfold deformationDirection
  rw [IsKilling.corootForm_rootSystem_eq_killing]
  rfl

end ClassicalFPP.ProperThetaStableParabolic
