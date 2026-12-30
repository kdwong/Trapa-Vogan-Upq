import ClassicalFPP.SectionSixUnitaryGroups
import ClassicalFPP.SectionFourUnitarySplitReflection
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NoncommRing

/-! The actual positive unitary split torus and the determinant character. -/

noncomputable section
open Matrix Module
open scoped Classical BigOperators TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem split_coordinate_sum_zero (r : J → J) (hr : Function.Involutive r)
    (t : J → ℂ) (ht : ∀ i, t (r i) = -t i) : (∑ i, t i) = 0 := by
  let e : J ≃ J := ⟨r, r, hr, hr⟩
  have hs : (∑ i, t (r i)) = ∑ i, t i :=
    Fintype.sum_equiv e (fun i ↦ t (r i)) t (fun _ ↦ rfl)
  simp only [ht, Finset.sum_neg_distrib] at hs
  have hz : (2 : ℂ) * (∑ i, t i) = 0 := by
    simpa only [two_mul] using (eq_neg_iff_add_eq_zero.mp hs.symm)
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

def positiveSplitDiagonalUnits (t : J → ℝ) : (Matrix J J ℂ)ˣ where
  val := Matrix.diagonal (fun i ↦ Complex.exp (t i : ℂ))
  inv := Matrix.diagonal (fun i ↦ Complex.exp (-(t i : ℂ)))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    exact Matrix.diagonal_one
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    exact Matrix.diagonal_one

def positiveSplitTorusUnits (s : (Matrix J J ℂ)ˣ) (t : J → ℝ) : (Matrix J J ℂ)ˣ :=
  s * positiveSplitDiagonalUnits t * s⁻¹

theorem positiveSplitTorus_det_one (s : (Matrix J J ℂ)ˣ)
    (r : J → J) (hr : Function.Involutive r) (t : J → ℝ)
    (ht : ∀ i, t (r i) = -t i) : (positiveSplitTorusUnits s t : Matrix J J ℂ).det = 1 := by
  change (s.val * Matrix.diagonal (fun i ↦ Complex.exp (t i : ℂ)) * s⁻¹.val).det = 1
  rw [Matrix.det_units_conj, Matrix.det_diagonal, ← Complex.exp_sum]
  have hs := split_coordinate_sum_zero r hr (fun i ↦ (t i : ℂ)) (by
    intro i
    rw [ht, Complex.ofReal_neg])
  rw [hs, Complex.exp_zero]

theorem positiveSplitDiagonal_preserves_gram (r : J → J) (t : J → ℝ)
    (ht : ∀ i, t (r i) = -t i) (G : Matrix J J ℂ)
    (hG : ∀ i j, j ≠ r i → G i j = 0) :
    star (positiveSplitDiagonalUnits t : Matrix J J ℂ) * G *
      (positiveSplitDiagonalUnits t : Matrix J J ℂ) = G := by
  change (Matrix.diagonal (fun i ↦ Complex.exp (t i : ℂ)))ᴴ * G *
    Matrix.diagonal (fun i ↦ Complex.exp (t i : ℂ)) = G
  rw [Matrix.diagonal_conjTranspose]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, Complex.star_def]
  rw [← Complex.exp_conj, Complex.conj_ofReal]
  by_cases hij : j = r i
  · subst j
    rw [ht, Complex.ofReal_neg]
    calc
      _ = (Complex.exp (t i : ℂ) * Complex.exp (-(t i : ℂ))) * G i (r i) := by ring
      _ = _ := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · rw [hG i j hij]
    simp

theorem positiveSplitTorus_preserves_form (s : (Matrix J J ℂ)ˣ)
    (H G : Matrix J J ℂ) (hs : star s.val * H * s.val = G)
    (r : J → J) (t : J → ℝ) (ht : ∀ i, t (r i) = -t i)
    (hG : ∀ i j, j ≠ r i → G i j = 0) :
    star (positiveSplitTorusUnits s t : Matrix J J ℂ) * H *
      (positiveSplitTorusUnits s t : Matrix J J ℂ) = H := by
  have hD := positiveSplitDiagonal_preserves_gram r t ht G hG
  let D := positiveSplitDiagonalUnits t
  change star (s.val * D.val * s⁻¹.val) * H * (s.val * D.val * s⁻¹.val) = H
  calc
    _ = star s⁻¹.val * (star D.val * (star s.val * H * s.val) * D.val) * s⁻¹.val := by
      rw [star_mul, star_mul]
      noncomm_ring
    _ = star s⁻¹.val * G * s⁻¹.val := by rw [hs, hD]
    _ = star s⁻¹.val * (star s.val * H * s.val) * s⁻¹.val := by rw [hs]
    _ = star (s.val * s⁻¹.val) * H * (s.val * s⁻¹.val) := by
      rw [star_mul]
      noncomm_ring
    _ = H := by simp

def splitCartanMatrix (s : (Matrix J J ℂ)ˣ) (t : J → ℝ) : Matrix J J ℂ :=
  s.val * Matrix.diagonal (fun i ↦ (t i : ℂ)) * s⁻¹.val

theorem splitCartanMatrix_trace_zero (s : (Matrix J J ℂ)ˣ)
    (r : J → J) (hr : Function.Involutive r) (t : J → ℝ)
    (ht : ∀ i, t (r i) = -t i) : (splitCartanMatrix s t).trace = 0 := by
  rw [splitCartanMatrix, Matrix.trace_mul_cycle]
  have hs : (s⁻¹ : (Matrix J J ℂ)ˣ).val * s.val = 1 := s.inv_val
  rw [hs, one_mul, Matrix.trace_diagonal]
  exact split_coordinate_sum_zero r hr (fun i ↦ (t i : ℂ)) (by
    intro i
    rw [ht, Complex.ofReal_neg])

theorem unitarySplitGram_reflection_support {p q : ℕ} {d : UnitaryBlockDatum p q}
    (e : Fin (p + q) ≃ d.SplitSlot) (i j : Fin (p + q))
    (hji : j ≠ SectionFour.unitarySplitReflection e i) : d.splitGram e i j = 0 := by
  unfold UnitaryBlockDatum.splitGram
  by_cases hpair : (e i).1 = (e j).1 ∧
    (e i).2.val + (e j).2.val + 1 = (d.block (e i).1).topSize + (d.block (e i).1).bottomSize
  · exfalso
    apply hji
    apply e.injective
    rw [SectionFour.unitarySplitReflection, e.apply_symm_apply]
    rcases hi : e i with ⟨k, l⟩
    rcases hj : e j with ⟨k', l'⟩
    rw [hi, hj] at hpair
    dsimp only at hpair
    obtain ⟨rfl, hsum⟩ := hpair
    have hl : l' = l.rev := Fin.ext (by
      have hlt := l.isLt
      have hlt' := l'.isLt
      change l'.val = (d.block k).topSize + (d.block k).bottomSize - (l.val + 1)
      omega)
    rw [hl]
  · simp only [if_neg hpair]

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- The original split basis gives actual form-preserving positive split elements. -/
def unitaryBlockPositiveSplitTorus (Q : C.BlockInductionCoordinates d B D)
    (t : Fin (p + q) → ℝ)
    (ht : ∀ i, t (SectionFour.unitarySplitReflection Q.order i) = -t i) :
    starFormPreservingUnits (unitarySignatureMatrix p q) :=
  ⟨positiveSplitTorusUnits Q.splitBasis t,
    positiveSplitTorus_preserves_form Q.splitBasis _ _ Q.hermitian
      (SectionFour.unitarySplitReflection Q.order) t ht
      (unitarySplitGram_reflection_support Q.order)⟩

theorem unitaryBlockPositiveSplitTorus_det_one (Q : C.BlockInductionCoordinates d B D)
    (t : Fin (p + q) → ℝ)
    (ht : ∀ i, t (SectionFour.unitarySplitReflection Q.order i) = -t i) :
    ((unitaryBlockPositiveSplitTorus Q t ht).val : UnitaryMatrixLie p q).det = 1 :=
  positiveSplitTorus_det_one Q.splitBasis (SectionFour.unitarySplitReflection Q.order)
    (SectionFour.unitarySplitReflection_involutive Q.order) t ht

theorem unitaryBlockPositiveSplitTorus_det_twist_trivial (Q : C.BlockInductionCoordinates d B D)
    (t : Fin (p + q) → ℝ)
    (ht : ∀ i, t (SectionFour.unitarySplitReflection Q.order i) = -t i) (n : ℤ) :
    (((unitaryBlockPositiveSplitTorus Q t ht).val : UnitaryMatrixLie p q).det) ^ n = 1 := by
  rw [unitaryBlockPositiveSplitTorus_det_one, _root_.one_zpow]

end ClassicalFPP.SectionSix
