import ClassicalFPP.SectionFourSymmetricTrace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Determinant

/-! The determinant character of the congruence action on symmetric matrices. -/

noncomputable section
open scoped BigOperators

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I : Type*} [Fintype I] [LinearOrder I]

abbrev symmetricUpperPairs (I : Type*) [LinearOrder I] := {ij : I × I // ij.1 ≤ ij.2}

instance : Fintype (symmetricUpperPairs I) := inferInstanceAs (Fintype {ij : I × I // ij.1 ≤ ij.2})

def symmetricCoordinates : symmetricMatrices I ≃ₗ[ℂ] (symmetricUpperPairs I → ℂ) where
  toFun B ij := B.val ij.val.1 ij.val.2
  invFun v := ⟨fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩, by
    apply Matrix.IsSymm.ext
    intro i j
    by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
    · have he := le_antisymm hij hji
      subst j
      simp
    · simp [hij, hji]
    · simp [hij, hji]
    · exact False.elim ((not_le.mp hij).not_ge (le_of_not_ge hji))⟩
  left_inv B := by
    apply Subtype.ext
    ext i j
    dsimp only
    split_ifs with hij
    · rfl
    · exact B.property.apply i j
  right_inv v := by
    funext ij
    simp [ij.property]
  map_add' B C := rfl
  map_smul' c B := rfl

def symmetricCongruence (A : Matrix I I ℂ) : Module.End ℂ (symmetricMatrices I) where
  toFun B := ⟨A * B.val * A.transpose, by
    change (A * B.val * A.transpose).transpose = A * B.val * A.transpose
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, B.property.eq, Matrix.mul_assoc]⟩
  map_add' B C := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c B := by
    apply Subtype.ext
    simp

@[simp] theorem symmetricCongruence_val (A : Matrix I I ℂ) (B : symmetricMatrices I) :
    (symmetricCongruence A B).val = A * B.val * A.transpose := rfl

@[simp] theorem symmetricCongruence_one : symmetricCongruence (1 : Matrix I I ℂ) = 1 := by
  ext B : 1
  apply Subtype.ext
  simp

theorem symmetricCongruence_mul (A B : Matrix I I ℂ) :
    symmetricCongruence (A * B) = symmetricCongruence A * symmetricCongruence B := by
  ext C : 1
  apply Subtype.ext
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

def symmetricCongruenceDet : Matrix I I ℂ →* ℂ where
  toFun A := LinearMap.det (symmetricCongruence A)
  map_one' := by rw [symmetricCongruence_one, map_one]
  map_mul' A B := by rw [symmetricCongruence_mul, map_mul]

theorem symmetricCongruence_diagonal_coordinates (a : I → ℂ) (B : symmetricMatrices I)
    (ij : symmetricUpperPairs I) :
    symmetricCoordinates (symmetricCongruence (Matrix.diagonal a) B) ij =
      (a ij.val.1 * a ij.val.2) * symmetricCoordinates B ij := by
  simp [symmetricCoordinates, Matrix.diagonal_transpose, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  ring

theorem symmetricCongruence_diagonal_det (a : I → ℂ) :
    symmetricCongruenceDet (Matrix.diagonal a) =
      ∏ ij : symmetricUpperPairs I, a ij.val.1 * a ij.val.2 := by
  let E := symmetricCoordinates (I := I)
  have he : E.toLinearMap.comp ((symmetricCongruence (Matrix.diagonal a)).comp E.symm.toLinearMap) =
      Matrix.toLin' (Matrix.diagonal (fun ij : symmetricUpperPairs I ↦ a ij.val.1 * a ij.val.2)) := by
    apply LinearMap.ext
    intro v
    funext ij
    change symmetricCoordinates (symmetricCongruence (Matrix.diagonal a) (E.symm v)) ij = _
    rw [symmetricCongruence_diagonal_coordinates]
    simp [E, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have ht := LinearMap.det_conj (symmetricCongruence (Matrix.diagonal a)) E
  rw [he, LinearMap.det_toLin', Matrix.det_diagonal] at ht
  exact ht.symm

private theorem symmetric_coordinate_count (i : I) :
    (Finset.univ.filter (fun j : I ↦ i ≤ j)).card +
        (Finset.univ.filter (fun j : I ↦ j ≤ i)).card = Fintype.card I + 1 := by
  have hu : (Finset.univ.filter (fun j : I ↦ i ≤ j)) ∪
      (Finset.univ.filter (fun j : I ↦ j ≤ i)) = Finset.univ := by
    ext j
    simp [le_total i j]
  have hi : (Finset.univ.filter (fun j : I ↦ i ≤ j)) ∩
      (Finset.univ.filter (fun j : I ↦ j ≤ i)) = {i} := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ by subst j; simp⟩
  have h := Finset.card_union_add_card_inter
    (Finset.univ.filter (fun j : I ↦ i ≤ j)) (Finset.univ.filter (fun j : I ↦ j ≤ i))
  rw [hu, hi, Finset.card_univ, Finset.card_singleton] at h
  exact h.symm

theorem symmetric_upper_product (a : I → ℂ) :
    (∏ ij : symmetricUpperPairs I, a ij.val.1 * a ij.val.2) =
      (∏ i, a i) ^ (Fintype.card I + 1) := by
  rw [← Finset.prod_subtype (Finset.univ.filter (fun ij : I × I ↦ ij.1 ≤ ij.2))
    (by intro ij; simp) (fun ij : I × I ↦ a ij.1 * a ij.2)]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  have hsplit (i j : I) : (if i ≤ j then a i * a j else 1) =
      (if i ≤ j then a i else 1) * (if i ≤ j then a j else 1) := by
    split_ifs <;> simp
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hswap : (∏ i, ∏ j, if i ≤ j then a j else (1 : ℂ)) =
      ∏ j, ∏ i, if i ≤ j then a j else (1 : ℂ) := Finset.prod_comm
  rw [hswap]
  have hup (i : I) : (∏ j, if i ≤ j then a i else (1 : ℂ)) =
      a i ^ (Finset.univ.filter (fun j : I ↦ i ≤ j)).card := by
    simp [Finset.prod_ite]
  have hlo (i : I) : (∏ j, if j ≤ i then a i else (1 : ℂ)) =
      a i ^ (Finset.univ.filter (fun j : I ↦ j ≤ i)).card := by
    simp [Finset.prod_ite]
  simp_rw [hup, hlo]
  rw [← Finset.prod_mul_distrib]
  simp_rw [← pow_add, symmetric_coordinate_count]
  exact Finset.prod_pow _ _ _

theorem symmetricCongruence_diagonal_character (a : I → ℂ) :
    symmetricCongruenceDet (Matrix.diagonal a) = (∏ i, a i) ^ (Fintype.card I + 1) := by
  rw [symmetricCongruence_diagonal_det, symmetric_upper_product]

private theorem matrix_character_transvection (χ : Matrix I I ℂ →* ℂ) (m : ℕ)
    (hdiag : ∀ a : I → ℂ, χ (Matrix.diagonal a) = (∏ i, a i) ^ m)
    (i j : I) (hij : i ≠ j) (c : ℂ) : χ (Matrix.transvection i j c) = 1 := by
  let a : I → ℂ := fun k ↦ if k = i then 2 else 1
  let D := Matrix.diagonal a
  have hD : χ D ≠ 0 := by
    rw [show D = Matrix.diagonal a from rfl, hdiag]
    apply pow_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    dsimp only [a]
    split_ifs <;> norm_num
  have hcomm : D * Matrix.transvection i j c = Matrix.transvection i j (2 * c) * D := by
    simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul]
    ext k l
    simp only [D, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.single, Matrix.of_apply]
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      simp [hik, hjl] <;> subst_vars <;> simp_all [a, Ne.symm hij]
  have hscale : χ (Matrix.transvection i j c) = χ (Matrix.transvection i j (2 * c)) := by
    have h := congrArg χ hcomm
    rw [map_mul, map_mul, mul_comm (χ (Matrix.transvection i j (2 * c)))] at h
    exact mul_left_cancel₀ hD h
  have hsq : χ (Matrix.transvection i j c) * χ (Matrix.transvection i j c) =
      χ (Matrix.transvection i j c) := by
    rw [← map_mul, Matrix.transvection_mul_transvection_same i j hij,
      show c + c = 2 * c by ring, ← hscale]
  have hne : χ (Matrix.transvection i j c) ≠ 0 := by
    have h := congrArg χ (Matrix.transvection_mul_transvection_same i j hij c (-c))
    simp only [map_mul, add_neg_cancel, Matrix.transvection_zero, map_one] at h
    exact left_ne_zero_of_mul_eq_one h
  apply mul_left_cancel₀ hne
  simpa only [mul_one] using hsq

theorem symmetricCongruence_transvection_character (i j : I) (hij : i ≠ j) (c : ℂ) :
    symmetricCongruenceDet (Matrix.transvection i j c) = 1 :=
  matrix_character_transvection symmetricCongruenceDet (Fintype.card I + 1)
    symmetricCongruence_diagonal_character i j hij c

theorem symmetricCongruence_determinant (A : Matrix I I ℂ) :
    LinearMap.det (symmetricCongruence A) = Matrix.det A ^ (Fintype.card I + 1) := by
  change symmetricCongruenceDet A = Matrix.det A ^ (Fintype.card I + 1)
  apply Matrix.diagonal_transvection_induction
    (fun B : Matrix I I ℂ ↦ symmetricCongruenceDet B = Matrix.det B ^ (Fintype.card I + 1)) A
  · intro a _
    rw [symmetricCongruence_diagonal_character, Matrix.det_diagonal]
  · intro t
    rw [Matrix.TransvectionStruct.toMatrix,
      symmetricCongruence_transvection_character t.i t.j t.hij,
      Matrix.det_transvection_of_ne t.i t.j t.hij, one_pow]
  · intro B C hB hC
    rw [map_mul, hB, hC, Matrix.det_mul, mul_pow]

theorem folded_common_determinant_character {d e : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin e) (Fin e) ℂ) :
    Matrix.det A ^ e * Matrix.det B ^ d *
        LinearMap.det (symmetricCongruence A) * LinearMap.det (symmetricCongruence B) =
      (Matrix.det A * Matrix.det B) ^ (d + e + 1) := by
  rw [symmetricCongruence_determinant, symmetricCongruence_determinant]
  simp only [Fintype.card_fin]
  rw [mul_pow]
  calc
    Matrix.det A ^ e * Matrix.det B ^ d * Matrix.det A ^ (d + 1) * Matrix.det B ^ (e + 1) =
        (Matrix.det A ^ e * Matrix.det A ^ (d + 1)) *
          (Matrix.det B ^ d * Matrix.det B ^ (e + 1)) := by ring
    _ = Matrix.det A ^ (d + e + 1) * Matrix.det B ^ (d + e + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1 <;> congr 1 <;> omega

end ClassicalFPP.SectionFour
