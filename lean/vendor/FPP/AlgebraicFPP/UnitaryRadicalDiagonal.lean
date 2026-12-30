import AlgebraicFPP.Symplectic.BlockRadicalEntries

/-! Evaluation of the normalizing trace on the compact diagonal. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 790000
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
local notation "S" => ↥(slots d.coordinateBlock)

/-- The original, compact Cartan coordinate entries of the radical. -/
def radicalCompactEquiv : Q.radical ≃ₗ[ℂ] ((S) → ℂ) where
  toFun X a := C.lie X.val a.val.1 a.val.2
  invFun f := ⟨C.lie.symm (strictMatrix d.coordinateBlock f),by
    rw [Q.radical_entries,C.lie.apply_symm_apply]
    exact strictMatrix_zero d.coordinateBlock f⟩
  left_inv X := by
    apply Subtype.ext
    apply (show Function.Injective C.lie from C.lie.injective)
    dsimp only
    rw [C.lie.apply_symm_apply]
    ext i j
    by_cases h : d.coordinateBlock j < d.coordinateBlock i
    · exact strictMatrix_apply d.coordinateBlock _ ⟨(i,j),(mem_slots _ _ _).mpr h⟩
    rw [strictMatrix_zero _ _ _ _ h,(Q.radical_entries _).mp X.property i j h]
  right_inv f := by
    funext a
    change C.lie (C.lie.symm (strictMatrix d.coordinateBlock f)) a.val.1 a.val.2 = _
    rw [C.lie.apply_symm_apply]
    exact strictMatrix_apply _ _ a
  map_add' X Y := by
    change (fun a : S ↦ C.lie (X.val + Y.val) a.val.1 a.val.2) = _
    rw [map_add]; rfl
  map_smul' z X := by
    change (fun a : S ↦ C.lie (z • X.val) a.val.1 a.val.2) = _
    rw [map_smul]; rfl

theorem radical_diagonal_trace (X : Q.parabolic) (b : (I) → ℂ)
    (hx : C.lie X.val = diagonal b) :
    LinearMap.trace ℂ Q.radical (Q.radicalAction X) =
      ∑ i, ∑ j, if d.coordinateBlock j < d.coordinateBlock i then b i - b j else 0 := by
  have h (Y : Q.radical) (a : S) :
      Q.radicalCompactEquiv (Q.radicalAction X Y) a =
        (b a.val.1 - b a.val.2) * Q.radicalCompactEquiv Y a := by
    change C.lie (Q.radicalAction X Y : g) _ _ =
      _ * C.lie Y.val _ _
    rw [Q.radical_bracket,C.lie.map_lie,hx,Ring.lie_def,Matrix.sub_apply,
      diagonal_mul,mul_diagonal]
    ring
  trans ∑ a : S, (b a.val.1 - b a.val.2)
  · rw [← LinearMap.trace_conj' _ Q.radicalCompactEquiv,
      LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (S)),Matrix.trace]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
    change Q.radicalCompactEquiv (Q.radicalAction X
      (Q.radicalCompactEquiv.symm (Pi.basisFun ℂ (S) a))) a = _
    rw [h,LinearEquiv.apply_symm_apply,Pi.basisFun_apply,Pi.single_eq_same,mul_one]
  rw [Finset.sum_coe_sort (slots d.coordinateBlock) (fun a ↦ b a.1 - b a.2)]
  unfold slots
  rw [Finset.sum_filter,Fintype.sum_prod_type]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
