import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisEvaluation

/-! The real angular evaluation for both orders of the definite rows. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitarySection UnitaryBlockDatum UnitaryRows
local notation "J" => d.DefiniteAxis
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ Y) (v : Y) (f : Y →ₗ[ℂ] ℂ)
open SpectralPolynomial.MatrixUnit
variable [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
namespace AxisEvaluation
variable {Q ρ v f} (h : Q.AxisEvaluation ρ v f)
include h

theorem laws (hd : d.IsValid) (l : ℂ →ₗ[ℝ] ℝ) (hl : l 1 = 1) :
    d.AxisLaws (Q.axisAction ρ) v (l.comp (f.restrictScalars ℝ)) := by
  have hreal (a : ℝ) (w : Y) : l ((a : ℂ) * f w) = a * l (f w) := by
    change l ((algebraMap ℝ ℂ a) * f w) = _
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  have hc (a : ℝ) : (a : ℂ) • v = a • v := IsScalarTower.algebraMap_smul ℂ a v
  constructor
  · change l (f v) = 1
    rw [h.normalize,hl]
  · intro a b hk hr
    have e := h.compact _ (Q.unitInLevi_compact hd a b hk hr)
    rw [Q.axisTwist_unit hd] at e
    change ρ (Q.axisUnit a b) v =
      (d.angularTrace 0 (C.lie (Q.axisUnit a b)) + _) • v at e
    change ρ (Q.axisUnit a b) v = _
    rw [e,Q.axis_angular hd]
    by_cases eq : a = b
    · simp only [if_pos eq,← hc]
      push_cast <;> rfl
    simp [eq]
  · intro a c b hac ei hr hk hs hij w
    have hp := (d.point_iff Q.order hac).mpr ei
    obtain ⟨y,hy,hf⟩ := Q.axis_upper hd a c b hp hr hk hij
    have hcb := hac.symm.trans hk
    have e := h.triangular (Q.unitInLevi a b hk + Q.unitInLevi c b hcb) y hy w
    have hab : a ≠ b := fun eq ↦ hr ((congrArg (fun z : J ↦ z.2.1) eq).trans hs.symm)
    have he : c = b ↔ a.2.2.val = b.2.2.val := by
      rw [ei]
      exact ⟨fun eq ↦ congrArg (fun z : J ↦ z.2.2.val) eq,
        fun eq ↦ d.axis_eq_of_point Q.order ((d.point_iff Q.order hcb).mpr eq) hs⟩
    rw [hf,map_add Q.axisTwist,Q.axisTwist_unit hd,Q.axisTwist_unit hd,
      if_neg hab,zero_add,congrArg d.rhoRadical hac.symm] at e
    simp only [he] at e
    change f (ρ (Q.axisUnit a b + Q.axisUnit c b) w) = _ at e
    rw [map_add,LinearMap.add_apply] at e
    simp only [axisAction,LinearMap.comp_apply,LinearMap.restrictScalars_apply]
    rw [← map_add,← map_add,e]
    by_cases eq : a.2.2.val = b.2.2.val
    · simp only [if_pos eq]
      rw [← hreal,Complex.ofReal_add _ (2*d.rhoRadical a.1),Complex.ofReal_mul,
        Complex.ofReal_ofNat]
    simp [eq]
  intro a b c hbc ei hr hk hij w
  have hp := (d.point_iff Q.order hbc).mpr ei
  obtain ⟨y,hy,hf⟩ := Q.axis_lower hd a b c hp hr hk hij
  have e := h.triangular (Q.unitInLevi a b hk - Q.unitInLevi a c (hk.trans hbc)) y hy w
  have hab : a ≠ b := fun eq ↦ hij.ne (congrArg (fun z : J ↦ z.2.2.val) eq.symm)
  have hac : a ≠ c := fun eq ↦ hij.ne (ei.trans
    (congrArg (fun z : J ↦ z.2.2.val) eq.symm))
  rw [hf,map_sub Q.axisTwist,Q.axisTwist_unit hd,Q.axisTwist_unit hd,if_neg hab,
    if_neg hac,sub_zero,add_zero,zero_mul] at e
  change f (ρ (Q.axisUnit a b - Q.axisUnit a c) w) = 0 at e
  rw [map_sub,LinearMap.sub_apply,map_sub] at e
  exact congrArg l (sub_eq_zero.mp e)

end AxisEvaluation

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
