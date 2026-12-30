import AlgebraicFPP.UnitaryRadicalDiagonal
import AlgebraicFPP.UnitaryShiftIdentity

/-! The full normalizing trace on the parabolic. -/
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
open UnitarySection UnitaryBlockDatum
local notation "J" => d.DefiniteAxis

local notation "S" => ↥(slots d.coordinateBlock)

theorem radical_basis_single (a : S) :
    C.lie (Q.radicalCompactEquiv.symm (Pi.basisFun ℂ (S) a)).val =
      Matrix.single a.val.1 a.val.2 (1 : ℂ) := by
  let X := Q.radicalCompactEquiv.symm (Pi.basisFun ℂ (S) a)
  ext i j
  by_cases h : d.coordinateBlock j < d.coordinateBlock i
  · let b : S := ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    change Q.radicalCompactEquiv X b = _
    rw [show Q.radicalCompactEquiv X = Pi.basisFun ℂ (S) a from
      Q.radicalCompactEquiv.apply_symm_apply _,Pi.basisFun_apply]
    by_cases e : a = b
    · subst a; simp [b]
    have h₀ : ¬(a.val.1 = i ∧ a.val.2 = j) :=
      fun he ↦ e (Subtype.ext (Prod.ext he.1 he.2))
    rw [Pi.single_eq_of_ne (Ne.symm e),Matrix.single_apply,if_neg h₀]
  have h₀ : ¬(a.val.1 = i ∧ a.val.2 = j) := by
    rintro ⟨he,hf⟩
    apply h
    rw [← he,← hf]
    exact (Finset.mem_filter.mp a.property).2
  rw [(Q.radical_entries X.val).mp X.property i j h,Matrix.single_apply,if_neg h₀]

theorem radical_trace_entries (X : Q.parabolic) :
    LinearMap.trace ℂ Q.radical (Q.radicalAction X) =
      d.radicalSum (fun i ↦ C.lie X.val i i) := by
  let b := fun i ↦ C.lie X.val i i
  trans ∑ a : S, (b a.val.1 - b a.val.2)
  · rw [← LinearMap.trace_conj' _ Q.radicalCompactEquiv,
      LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (S)),Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
    change C.lie (Q.radicalAction X
      (Q.radicalCompactEquiv.symm (Pi.basisFun ℂ (S) a)) : g) a.val.1 a.val.2 = _
    rw [Q.radical_bracket,C.lie.map_lie,Q.radical_basis_single,Ring.lie_def,
      Matrix.sub_apply,Matrix.mul_single_apply_same,Matrix.single_mul_apply_same]
    simp [b]
  rw [Finset.sum_coe_sort (slots d.coordinateBlock) (fun a ↦ b a.1 - b a.2)]
  unfold slots
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  rfl

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
