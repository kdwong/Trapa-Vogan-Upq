import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisLevi
import AlgebraicFPP.UnitaryCompactProjection

/-! Expansion of the compact Levi action in definite matrix units. -/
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

open Finset

theorem axisDuals_support (hd : d.IsValid) (u : J) (i : I)
    (hi : Q.axisDuals u i ≠ 0) :
    d.coordinateBlock i = u.1 ∧ (!(row p q i)) = u.2.1 := by
  have e := congrArg (fun Z : Matrix (J) (J) ℂ ↦ Z u u) (Q.axisDuals_columns hd)
  rw [Matrix.mul_apply,Matrix.one_apply,if_pos rfl] at e
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
  have h : C.lie (Q.axisUnit u u) j i ≠ 0 := by
    rw [Q.axis_basis_entry]
    exact mul_ne_zero (right_ne_zero_of_mul hj) hi
  exact ⟨(Q.axis_support _ _ _ _ h).2,(Q.axis_rows hd _ _ _ _ h).2⟩

def inAxes (x : g) : Matrix J J ℂ := Q.axisDuals * C.lie x * Q.axisColumns

theorem axis_expansion (hd : d.IsValid) (x : g) :
    x = ∑ i, ∑ j, Q.inAxes x i j • Q.axisUnit i j := by
  have h : Q.axisColumns * (Q.inAxes x * Q.axisDuals) = C.lie x := by
    rw [inAxes,Matrix.mul_assoc _ Q.axisColumns, Q.axisColumns_duals hd,Matrix.mul_one,
      ← Matrix.mul_assoc,Q.axisColumns_duals hd,Matrix.one_mul]
  apply C.lie.injective
  simp only [map_sum,map_smul]
  refine Matrix.ext fun i j ↦ ?_
  rw [show C.lie.toLieHom x i j = _ from congrArg (fun B : Matrix I I ℂ ↦ B i j) h.symm]
  simp only [Matrix.mul_apply,mul_sum,Matrix.sum_apply,Matrix.smul_apply,
    Q.axis_basis_entry,smul_eq_mul]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  rw [show C.lie.toLieHom (Q.axisUnit u v) i j = _ from Q.axis_basis_entry u v i j]
  ring

theorem compact_inAxes (hd : d.IsValid) (x : Q.levi)
    (hx : ∃ T, Q.leviPair.inclusion T = x) (a b : J) (he : Q.inAxes x.val a b ≠ 0) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 := by
  rw [inAxes,Matrix.mul_apply] at he
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero he
  have hr := Q.axisColumns_support hd b j (right_ne_zero_of_mul hj)
  have hh := left_ne_zero_of_mul hj
  rw [Matrix.mul_apply] at hh
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hl := Q.axisDuals_support hd a i (left_ne_zero_of_mul hi)
  have hm := right_ne_zero_of_mul hi
  have hk : d.coordinateBlock i = d.coordinateBlock j :=
    Classical.byContradiction fun h ↦ hm ((Q.levi_entries _).mp x.property i j h)
  have hs : row p q i = row p q j :=
    Classical.byContradiction fun h ↦ hm ((Q.compact_levi x).mp hx i j h)
  exact ⟨hl.1.symm.trans (hk.trans hr.1),hl.2.symm.trans ((congrArg Bool.not hs).trans hr.2)⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
