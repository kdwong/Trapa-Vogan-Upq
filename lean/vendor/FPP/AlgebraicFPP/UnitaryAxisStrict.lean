import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisTriangular

/-! The lower combination is strictly upper triangular in the split basis. -/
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

theorem axis_lower (hd : d.IsValid) (a b c : J)
    (hbc : d.axisPoint Q.order b = d.axisPoint Q.order c) (hr : b.2.1 ≠ c.2.1)
    (hk : a.1 = b.1) (hlt : b.2.2.val < a.2.2.val) :
    ∃ x : Q.borel, x.val = Q.axisUnit a b - Q.axisUnit a c ∧
      Q.inducingDifferential x = 0 := by
  let X := Q.axisUnit a b - Q.axisUnit a c
  let j := d.mirror Q.order (d.axisPoint Q.order b)
  have hx : X ∈ Q.levi := by
    have hac : a.1 = c.1 := by
      rw [hk,← (d.order_axis Q.order b).1,hbc,(d.order_axis Q.order c).1]
    exact Q.levi.sub_mem (Q.axis_mem _ _ hk) (Q.axis_mem _ _ hac)
  have hz (i l : I) (h : (Q.order l).2.val ≤ (Q.order i).2.val) :
      Q.splitCoordinates X i l = 0 := by
    unfold X
    rw [map_sub,Q.split_axis,Q.split_axis,Matrix.sub_apply]
    change d.axisColumn Q.order a i * d.axisDual Q.order b l -
      d.axisColumn Q.order a i * d.axisDual Q.order c l = 0
    rw [← mul_sub,← Pi.sub_apply,(d.opposite_column Q.order hbc hr).2,Pi.smul_apply]
    by_cases e : l = j
    · subst l
      unfold j at h
      rw [(d.reflected_axis Q.order b).2] at h
      by_cases hi : d.axisColumn Q.order a i = 0
      · rw [hi,zero_mul]
      have hl := (d.column_range Q.order hd hi).2
      have heq := congrArg (fun k ↦ (d.block k).topSize + (d.block k).bottomSize) hk
      have hh := (d.axis_width hd a).1
      omega
    rw [Pi.single_eq_of_ne e,smul_zero,mul_zero]
  let x : Q.borel := ⟨X,(Q.borel_entries X).mpr ⟨hx,fun i l h ↦ hz i l h.le⟩⟩
  refine ⟨x,rfl,?_⟩
  unfold inducingDifferential
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact mul_eq_zero_of_right _ (hz i i le_rfl)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
