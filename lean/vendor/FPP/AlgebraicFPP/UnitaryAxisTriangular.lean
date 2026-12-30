import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisLevi
import AlgebraicFPP.UnitaryDefiniteTriangular
import AlgebraicFPP.Symplectic.BlockEvaluation

/-! The upper triangular combination in a pair of possibly unequal rows. -/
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

theorem axis_upper (hd : d.IsValid) (a c b : J)
    (hac : d.axisPoint Q.order a = d.axisPoint Q.order c) (hr : a.2.1 ≠ c.2.1)
    (hk : a.1 = b.1) (hle : a.2.2.val ≤ b.2.2.val) :
    ∃ x : Q.borel, x.val = Q.axisUnit a b + Q.axisUnit c b ∧
      Q.inducingDifferential x =
        if a.2.2.val = b.2.2.val then
          ((d.leviContent a.1 + (d.block a.1).padded b.2.2.val +
            (((d.block a.1).topSize + (d.block a.1).bottomSize : ℝ)-1)/2 -
              b.2.2.val : ℝ) : ℂ)
        else 0 := by
  let X := Q.axisUnit a b + Q.axisUnit c b
  let j := d.axisPoint Q.order a
  have hx : X ∈ Q.levi := by
    have hcb : c.1 = b.1 := by
      rw [← (d.order_axis Q.order c).1,← hac,(d.order_axis Q.order a).1,hk]
    exact Q.levi.add_mem (Q.axis_mem _ _ hk) (Q.axis_mem _ _ hcb)
  have hm (i l : I) : Q.splitCoordinates X i l =
      (((2 : ℂ) • Pi.single j 1 : I → ℂ) i) * d.axisDual Q.order b l := by
    unfold X
    rw [map_add,Q.split_axis,Q.split_axis,Matrix.add_apply]
    change d.axisColumn Q.order a i * d.axisDual Q.order b l +
      d.axisColumn Q.order c i * d.axisDual Q.order b l = _
    rw [← add_mul,← Pi.add_apply,(d.opposite_column Q.order hac hr).1]
  have hz (i l : I) (h : (Q.order l).2.val < (Q.order i).2.val) :
      Q.splitCoordinates X i l = 0 := by
    rw [hm,Pi.smul_apply]
    by_cases e : i = j
    · subst i
      rw [show (Q.order j).2.val = a.2.2.val from (d.order_axis Q.order a).2] at h
      have he : d.axisColumn Q.order b l = 0 := by
        by_contra hn
        exact (not_lt.mpr (hle.trans (d.column_range Q.order hd hn).1)) h
      rw [axisDual,Pi.smul_apply,he,smul_zero,mul_zero]
    rw [Pi.single_eq_of_ne e,smul_zero,zero_mul]
  let x : Q.borel := ⟨X,(Q.borel_entries X).mpr ⟨hx,hz⟩⟩
  refine ⟨x,rfl,?_⟩
  let w (i : I) : ℝ := d.leviContent (Q.order i).1 + d.splitExponent (Q.order i) +
    d.splitRho (Q.order i)
  change ∑ i, (w i : ℂ) * Q.splitCoordinates X i i = _
  rw [Finset.sum_eq_single j]
  · rw [hm,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,axisDual,Pi.smul_apply,
      show d.axisColumn Q.order b j = _ from d.column_point Q.order hd a b]
    by_cases h : a.2.2.val = b.2.2.val
    · rw [if_pos ((d.point_iff Q.order hk).mpr h),if_pos h]
      have ha := d.paired_opposite Q.order hac hr
      have hb := d.paired_of_point Q.order ((d.point_iff Q.order hk).mpr h) ha
      have hw : w j = d.leviContent a.1 + (d.block a.1).padded b.2.2.val +
          (((d.block a.1).topSize + (d.block a.1).bottomSize : ℝ)-1)/2 - b.2.2.val := by
        unfold w j
        rw [axisPoint,Q.order.apply_symm_apply]
        unfold axisPaired at ha
        simp only [splitExponent,splitRho,UnitaryBlock.padded,← h,dif_pos ha,Nat.cast_add]
        ring
      rw [if_pos hb,hw,smul_eq_mul]
      ring
    rw [if_neg (mt (d.point_iff Q.order hk).mp h),if_neg h,smul_zero,mul_zero,mul_zero]
  · intro i _ hi
    rw [hm,Pi.smul_apply,Pi.single_eq_of_ne hi,smul_zero,zero_mul,mul_zero]
  simp

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
