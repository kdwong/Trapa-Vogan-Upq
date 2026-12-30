import ClassicalFPP.UnitaryBlockInduction

/-! The central grading in the ordinary and split block coordinates. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- The diagonal with integer entries indexed by the ordered blocks. -/
def blockHeight (d : UnitaryBlockDatum p q) (i : Fin (p+q)) : ℝ :=
  (d.coordinateBlock i).val

def heightMatrix (d : UnitaryBlockDatum p q) : UnitaryMatrixLie p q :=
  diagonal (fun i ↦ (blockHeight d i : ℂ))

theorem height_le (i j : Fin (p+q)) :
    blockHeight d i < blockHeight d j ↔ d.coordinateBlock i < d.coordinateBlock j := by
  unfold blockHeight
  rw [Nat.cast_lt]
  exact Iff.rfl

theorem height_levi (H : g) (he : C.lie H = heightMatrix d) : H ∈ Q.levi := by
  apply (Q.levi_entries H).mpr
  intro i j hij
  rw [he,heightMatrix,diagonal_apply_ne _ (fun h ↦ hij (congrArg d.coordinateBlock h))]

theorem height_central (H : Q.levi) (he : C.lie H.val = heightMatrix d)
    (X : Q.levi) : ⁅H,X⁆ = 0 := by
  apply Subtype.ext
  apply (show Function.Injective C.lie from C.lie.injective)
  change C.lie ⁅H.val,X.val⁆ = C.lie 0
  rw [C.lie.map_lie,map_zero,he,Ring.lie_def,sub_eq_zero,heightMatrix]
  refine Matrix.ext fun i j ↦ ?_
  rw [diagonal_mul,mul_diagonal]
  by_cases h : d.coordinateBlock i = d.coordinateBlock j
  · rw [blockHeight,blockHeight,h,mul_comm]
  rw [(Q.levi_entries X.val).mp X.property i j h,mul_zero,zero_mul]

/-- The split basis is supported block by block. Consequently the same
diagonal remains diagonal after the change to the maximally split Cartan. -/
theorem height_split :
    (Q.splitBasis⁻¹ : UnitaryMatrixLie p q) * heightMatrix d * (Q.splitBasis : UnitaryMatrixLie p q) =
      diagonal (fun i ↦ ((Q.order i).1.val : ℂ)) := by
  have he : heightMatrix d * (Q.splitBasis : UnitaryMatrixLie p q) =
      (Q.splitBasis : UnitaryMatrixLie p q) * diagonal (fun i ↦ ((Q.order i).1.val : ℂ)) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [heightMatrix,diagonal_mul,mul_diagonal]
    by_cases h : d.coordinateBlock i = (Q.order j).1
    · rw [blockHeight,h,Complex.ofReal_natCast,mul_comm]
    rw [Q.support i j h,mul_zero,zero_mul]
  have hs := Matrix.nonsing_inv_mul (Q.splitBasis : UnitaryMatrixLie p q)
    ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,hs,one_mul]

theorem height_borel (H : g) (he : C.lie H = heightMatrix d) : H ∈ Q.borel := by
  refine (Q.borel_entries H).mpr ⟨Q.height_levi H he,?_⟩
  intro i j hij
  rw [he,Q.height_split]
  exact diagonal_apply_ne _ (fun h ↦ by subst j; exact (lt_irrefl _ hij))

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
