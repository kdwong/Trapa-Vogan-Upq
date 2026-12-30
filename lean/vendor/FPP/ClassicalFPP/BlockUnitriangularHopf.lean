import ClassicalFPP.BlockTriangularHopf
import ClassicalFPP.TangentHopfQuotient
import ClassicalFPP.SectionFourTangentDualNumbers

noncomputable section

open Matrix TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

universe u v

section Matrices

variable {ι Γ R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder Γ] [CommRing R]
    (w : ι → Γ)

/-- The matrix obtained by retaining the equal-weight blocks. -/
def equalWeightBlockPart (X : Matrix ι ι R) : Matrix ι ι R :=
  of fun i j ↦ if w i = w j then X i j else 0

theorem equalWeightBlockPart_one : equalWeightBlockPart w (1 : Matrix ι ι R) = 1 := by
  ext i j
  by_cases h : w i = w j
  · simp [equalWeightBlockPart, h]
  · have hij : i ≠ j := fun e ↦ h (congrArg w e)
    simp [equalWeightBlockPart, h, Matrix.one_apply_ne hij]

theorem equalWeightBlockPart_mul {X Y : Matrix ι ι R}
    (hX : X.BlockTriangular w) (hY : Y.BlockTriangular w) :
    equalWeightBlockPart w (X * Y) =
      equalWeightBlockPart w X * equalWeightBlockPart w Y := by
  ext i j
  simp only [equalWeightBlockPart, Matrix.of_apply, Matrix.mul_apply]
  by_cases hij : w i = w j
  · rw [if_pos hij]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy (w k) (w i) with hlt | he | hgt
    · rw [hX hlt, if_neg hlt.ne.symm, zero_mul, zero_mul]
    · rw [if_pos he.symm, if_pos (he.trans hij)]
    · rw [hY (hij ▸ hgt), if_neg hgt.ne, zero_mul, mul_zero]
  · rw [if_neg hij]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : w i = w k
    · rw [if_neg (fun h' ↦ hij (h.trans h')), mul_zero]
    · rw [if_neg h, zero_mul]

end Matrices

variable {B V : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  {n : ℕ} (b : Module.Basis (Fin n) ℂ V)
  {Γ : Type v} [LinearOrder Γ] (w : Fin n → Γ)

local notation "M" => coefficientMatrix (C := B) b
local notation "N" => M - 1

private abbrev AtOrBelow := { ij : Fin n × Fin n // w ij.2 ≤ w ij.1 }
private abbrev strictDefect (ij : AtOrBelow w) : B := N ij.val.1 ij.val.2

/-- Block unitriangularity is expressed by the vanishing of the
non-strict triangular coefficients of the matrix minus the identity. -/
def blockUnitriangularHopfIdeal : TauCeti.HopfIdeal ℂ B := by
  classical
  let J : Ideal B := Ideal.span (Set.range (strictDefect (B := B) b w))
  let Δ := Bialgebra.comulAlgHom ℂ B
  let L : B →ₐ[ℂ] B ⊗[ℂ] B := Algebra.TensorProduct.includeLeft
  let R : B →ₐ[ℂ] B ⊗[ℂ] B := Algebra.TensorProduct.includeRight
  have hM : (M).map Δ = (M).map L * (M).map R := by
    ext i j
    rw [Matrix.map_apply, Matrix.mul_apply]
    change Coalgebra.comul (R := ℂ) (M i j) = _
    rw [comul_coefficientMatrix_eq_sum]
    simp only [Matrix.map_apply, L, R, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  have hN : (N).map Δ = (N).map L * (N).map R + (N).map L + (N).map R := by
    simp only [Matrix.map_sub Δ (map_sub Δ), Matrix.map_sub L (map_sub L),
      Matrix.map_sub R (map_sub R), Matrix.map_one Δ (map_zero Δ) (map_one Δ),
      Matrix.map_one L (map_zero L) (map_one L),
      Matrix.map_one R (map_zero R) (map_one R), hM]
    noncomm_ring
  have hj {i j : Fin n} (h : w j ≤ w i) : N i j ∈ J :=
    Ideal.subset_span ⟨⟨(i, j), h⟩, rfl⟩
  refine TauCeti.HopfIdeal.ofSpan (Set.range (strictDefect (B := B) b w)) ?_ ?_ ?_
  · rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    let T := Ideal.leftTensorIdeal ℂ B J ⊔ Ideal.rightTensorIdeal ℂ B J
    change ((N).map Δ) i j ∈ T
    rw [hN, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
    apply T.add_mem (T.add_mem ?_ ?_) ?_
    · apply Ideal.sum_mem
      intro k _
      by_cases hik : w k ≤ w i
      · exact T.mul_mem_right _
          ((show Ideal.leftTensorIdeal ℂ B J ≤ T from le_sup_left)
            (Ideal.includeLeft_mem_leftTensorIdeal ℂ B (hj hik)))
      · exact T.mul_mem_left _
          ((show Ideal.rightTensorIdeal ℂ B J ≤ T from le_sup_right)
            (Ideal.includeRight_mem_rightTensorIdeal ℂ B
              (hj (hij.trans (le_of_lt (lt_of_not_ge hik))))))
    · exact (show Ideal.leftTensorIdeal ℂ B J ≤ T from le_sup_left)
        (Ideal.includeLeft_mem_leftTensorIdeal ℂ B (hj hij))
    · exact (show Ideal.rightTensorIdeal ℂ B J ≤ T from le_sup_right)
        (Ideal.includeRight_mem_rightTensorIdeal ℂ B (hj hij))
  · rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    change (Bialgebra.counitAlgHom ℂ B) (M i j - (1 : Matrix (Fin n) (Fin n) B) i j) = 0
    rw [map_sub]
    rw [show (Bialgebra.counitAlgHom ℂ B) (M i j) =
      (if i = j then (1 : ℂ) else 0) from counit_coefficientMatrix b i j]
    simp only [Matrix.one_apply, apply_ite, map_one, map_zero, sub_self]
    by_cases h : i = j <;> simp [h]
  · rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    let p := Ideal.Quotient.mk J
    let X := (M).map p
    let Y := ((M).map (HopfAlgebra.antipode ℂ (A := B))).map p
    have hx' {i j : Fin n} (h : w j ≤ w i) :
        X i j = (1 : Matrix (Fin n) (Fin n) (B ⧸ J)) i j := by
      have he := Ideal.Quotient.eq_zero_iff_mem.mpr (hj h)
      change p (M i j - (1 : Matrix (Fin n) (Fin n) B) i j) = 0 at he
      rw [map_sub] at he
      exact (sub_eq_zero.mp he).trans
        (congrArg (fun T : Matrix (Fin n) (Fin n) (B ⧸ J) ↦ T i j)
          (Matrix.map_one p (map_zero p) (map_one p)))
    have hx : X.BlockTriangular w := by
      intro i j h
      rw [hx' h.le, Matrix.one_apply_ne (fun e ↦ h.ne (congrArg w e).symm)]
    have hxy : Y * X = 1 := by
      have h := congrArg (fun X : Matrix (Fin n) (Fin n) B ↦ X.map p)
        (map_antipode_mul_coefficientMatrix (C := B) b)
      simpa only [Matrix.map_mul, Matrix.map_one p (map_zero p) (map_one p)] using h
    letI : Invertible X := invertibleOfLeftInverse X Y hxy
    have hy : Y.BlockTriangular w := by
      rw [show Y = X⁻¹ from (Matrix.inv_eq_left_inv hxy).symm]
      exact Matrix.blockTriangular_inv_of_blockTriangular hx
    have hblockX : equalWeightBlockPart w X = 1 := by
      ext i j
      by_cases h : w i = w j
      · simp only [equalWeightBlockPart, Matrix.of_apply, if_pos h, hx' h.ge]
      · simp [equalWeightBlockPart, h, Matrix.one_apply_ne (fun e ↦ h (congrArg w e))]
    have hblockY : equalWeightBlockPart w Y = 1 := by
      have h := equalWeightBlockPart_mul w hy hx
      rw [hxy, equalWeightBlockPart_one, hblockX, mul_one] at h
      exact h.symm
    have hYij : Y i j = (1 : Matrix (Fin n) (Fin n) (B ⧸ J)) i j := by
      rcases eq_or_lt_of_le hij with h | h
      · exact (if_pos h.symm).symm.trans (congrFun (congrFun hblockY i) j)
      · rw [hy h, Matrix.one_apply_ne (fun e ↦ h.ne (congrArg w e).symm)]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p ((HopfAlgebra.antipode ℂ (A := B))
      (M i j - (1 : Matrix (Fin n) (Fin n) B) i j)) = 0
    rw [map_sub, map_sub]
    change Y i j - ((1 : Matrix (Fin n) (Fin n) B).map
      (HopfAlgebra.antipode ℂ (A := B))).map p i j = 0
    rw [Matrix.map_one (HopfAlgebra.antipode ℂ (A := B))
        (map_zero _) HopfAlgebra.antipode_one,
      Matrix.map_one p (map_zero p) (map_one p), hYij, sub_self]

theorem blockUnitriangularHopfIdeal_toIdeal :
    (blockUnitriangularHopfIdeal b w).toIdeal =
      Ideal.span (Set.range (strictDefect (B := B) b w)) := rfl

theorem blockUnitriangularHopfIdeal_le_ker_iff
    {C : Type*} [CommRing C] [Algebra ℂ C] (p : B →ₐ[ℂ] C) :
    (blockUnitriangularHopfIdeal b w).toIdeal ≤ RingHom.ker p.toRingHom ↔
      ∀ i j, w j ≤ w i → ((M).map p) i j = (1 : Matrix (Fin n) (Fin n) C) i j := by
  rw [blockUnitriangularHopfIdeal_toIdeal, Ideal.span_le]
  constructor
  · intro h i j hij
    have he := h (show N i j ∈ Set.range (strictDefect (B := B) b w) from ⟨⟨(i, j), hij⟩, rfl⟩)
    change p (M i j - (1 : Matrix (Fin n) (Fin n) B) i j) = 0 at he
    rw [map_sub] at he
    exact (sub_eq_zero.mp he).trans
      (congrArg (fun T : Matrix (Fin n) (Fin n) C ↦ T i j)
        (Matrix.map_one p (map_zero p) (map_one p)))
  · rintro h _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    change p (M i j - (1 : Matrix (Fin n) (Fin n) B) i j) = 0
    rw [map_sub]
    apply sub_eq_zero.mpr
    exact (h i j hij).trans
      (congrArg (fun T : Matrix (Fin n) (Fin n) C ↦ T i j)
        (Matrix.map_one p (map_zero p) (map_one p))).symm

end ClassicalFPP.RationalComodule
