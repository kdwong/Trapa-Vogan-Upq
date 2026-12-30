import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisBasis
import AlgebraicFPP.UnitaryDefiniteNormalization

/-! The definite matrix units and their two traces on the inducing Levi. -/
noncomputable section
open Finset CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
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

theorem axis_mem (u v : J) (h : u.1 = v.1) : Q.axisUnit u v ∈ Q.levi := by
  rw [Q.levi_entries]
  intro i j hij
  by_contra hn
  obtain ⟨hi,hj⟩ := Q.axis_support u v i j hn
  exact hij (hi.trans (h.trans hj.symm))

def unitInLevi (u v : J) (h : u.1 = v.1) : Q.levi :=
  ⟨Q.axisUnit u v,Q.axis_mem u v h⟩

theorem unitInLevi_compact (hd : d.IsValid) (u v : J)
    (h : u.1 = v.1) (hr : u.2.1 = v.2.1) :
    ∃ D, Q.leviPair.inclusion D = Q.unitInLevi u v h := by
  rw [Q.compact_split_iff]
  change d.splitGram Q.order * Q.splitCoordinates (Q.axisUnit u v) *
    d.splitGram Q.order = Q.splitCoordinates (Q.axisUnit u v)
  rw [Q.split_axis,axisMatrix,mul_vecMulVec,vecMulVec_mul,
    (d.axis_gram Q.order hd u).1,(d.axis_gram Q.order hd v).2,smul_vecMulVec,
    vecMulVec_smul,smul_smul,hr,axisSign_sq,one_smul]

theorem axis_radical (hd : d.IsValid) (u v : J) (h : u.1 = v.1) :
    LinearMap.trace ℂ Q.radical
      (Q.radicalAction (LieSubalgebra.inclusion Q.levi_le (Q.unitInLevi u v h))) =
      if u = v then 2 * (d.rhoRadical u.1 : ℂ) else 0 := by
  rw [Q.radical_trace_entries,d.radicalSum_eq hd]
  trans 2 * (d.rhoRadical u.1 : ℂ) * Matrix.trace (C.lie (Q.axisUnit u v))
  · simp only [Matrix.trace,Matrix.diag_apply,mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    change _ * C.lie (Q.axisUnit u v) i i = _
    by_cases he : C.lie (Q.axisUnit u v) i i = 0
    · rw [he,mul_zero,mul_zero]
    rw [(Q.axis_support _ _ _ _ he).1]
  rw [Q.axis_trace hd]
  split <;> simp

theorem axis_angular (hd : d.IsValid) (u v : J) :
    d.angularTrace 0 (C.lie (Q.axisUnit u v)) =
      if u = v then (d.leviContent u.1 : ℂ) + blockRowOrientation u.2.1 (d.block u.1) else 0 := by
  let c := (d.leviContent u.1 : ℂ) + blockRowOrientation u.2.1 (d.block u.1)
  trans c * Matrix.trace (C.lie (Q.axisUnit u v))
  · simp only [angularTrace,PolarRestriction.weightedTrace,LinearMap.coe_mk,AddHom.coe_mk,
      Matrix.trace,Matrix.diag_apply,mul_sum,Complex.ofReal_zero,sub_zero]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases he : C.lie (Q.axisUnit u v) i i = 0
    · rw [he,mul_zero,mul_zero]
    have hk := (Q.axis_support _ _ _ _ he).1
    have hr := (Q.axis_rows hd _ _ _ _ he).1
    unfold c
    rw [← hr,← hk]
    obtain ⟨j|j,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)).surjective i <;>
      simp [angularWeight,coordinateBlock,UnitarySection.row,blockRowOrientation] <;> ring <;> simp
  rw [Q.axis_trace hd]
  unfold c
  split <;> simp

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
