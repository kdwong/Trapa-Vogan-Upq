import ClassicalFPP.SectionFourUnitaryCartanDeterminant
import AlgebraicFPP.Symplectic.BlockCoordinateProjection

/-! Support in a basis adapted to the split Cartan of the block Levi. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

section Matrix
variable {n t : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

def conjugateBasis (s : GeneralLinearGroup (Fin n) ℂ) : Mat ≃ₗ⁅ℂ⁆ Mat where
  toFun x := (s : Mat)⁻¹ * x * (s : Mat)
  invFun x := (s : Mat) * x * (s : Mat)⁻¹
  left_inv x := by
    have h := Matrix.mul_nonsing_inv (s : Mat) ((Matrix.isUnit_iff_isUnit_det _).mp s.isUnit)
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,one_mul,Matrix.mul_assoc,h,mul_one]
  right_inv x := by
    have h := Matrix.nonsing_inv_mul (s : Mat) ((Matrix.isUnit_iff_isUnit_det _).mp s.isUnit)
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,one_mul,Matrix.mul_assoc,h,mul_one]
  map_add' x y := by rw [mul_add,add_mul]
  map_smul' a x := by rw [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
  map_lie' {x y} := by
    rw [Ring.lie_def,Ring.lie_def,mul_sub,sub_mul,ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul,
      ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul]

theorem support_product {a b : Fin n → Fin t} {s u x : Mat}
    (hs : ∀ i j, b i ≠ a j → s i j = 0) (hu : ∀ i j, a i ≠ b j → u i j = 0)
    (R : Fin t → Fin t → Prop)
    (hx : ∀ i j, R (a i) (a j) → x i j = 0) :
    ∀ i j, R (b i) (b j) → (s * x * u) i j = 0 := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : a k = b j
  · rw [Matrix.mul_apply]
    apply mul_eq_zero_of_left
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : b i = a l
    · rw [hx l k (by rwa [← hl,hk]),mul_zero]
    rw [hs i l hl,zero_mul]
  rw [hu k j hk,mul_zero]

end Matrix

local notation "M" => UnitaryMatrixLie p q
local notation "b" => fun i ↦ (Q.order i).1

def splitCoordinates : g ≃ₗ⁅ℂ⁆ M :=
  C.lie.trans (conjugateBasis Q.splitBasis)

theorem inverse_off_block (i j : Fin (p + q)) (h : (Q.order i).1 ≠ d.coordinateBlock j) :
    ((Q.splitBasis : M)⁻¹) i j = 0 := by
  rw [Matrix.inv_eq_left_inv Q.orthonormal,Matrix.conjTranspose_apply,Q.support j i h.symm,star_zero]

theorem split_support (R : Fin d.length → Fin d.length → Prop) (x : g) :
    (∀ i j, R (d.coordinateBlock i) (d.coordinateBlock j) → C.lie x i j = 0) ↔
      ∀ i j, R ((b) i) ((b) j) → Q.splitCoordinates x i j = 0 := by
  constructor
  · exact support_product Q.inverse_off_block Q.support R
  intro h
  have hv := support_product Q.support Q.inverse_off_block R h
  have he : (Q.splitBasis : M) * Q.splitCoordinates x * (Q.splitBasis : M)⁻¹ = C.lie x :=
    (conjugateBasis Q.splitBasis).symm_apply_apply (C.lie x)
  rwa [he] at hv

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
