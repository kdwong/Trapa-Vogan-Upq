import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring

/-! The noncompact nilradical in actual paired orthogonal matrix coordinates. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The two signs of the diagonal Cartan involution. -/
def rowSign (b : Bool) : ℂ := if b then 1 else -1

def matrixTheta (c : J → Bool) (M : Matrix J J ℂ) : Matrix J J ℂ :=
  fun i j ↦ (rowSign (c i) * rowSign (c j)) * M i j

theorem matrixTheta_eq_neg_iff (c : J → Bool) (M : Matrix J J ℂ) :
    matrixTheta c M = -M ↔ ∀ i j, c i = c j → M i j = 0 := by
  constructor
  · intro h i j hij
    have hc : rowSign (c i) * rowSign (c j) = 1 := by
      rw [hij]
      cases c j <;> norm_num [rowSign]
    have he : M i j = -M i j := by
      simpa only [matrixTheta, Matrix.neg_apply, hc, one_mul] using congrArg (fun N ↦ N i j) h
    have hz : (2 : ℂ) * M i j = 0 := by
      simpa only [two_mul] using (eq_neg_iff_add_eq_zero.mp he)
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  · intro h
    ext i j
    change (rowSign (c i) * rowSign (c j)) * M i j = -M i j
    by_cases hij : c i = c j
    · rw [h i j hij]
      simp
    · have hc : rowSign (c i) * rowSign (c j) = -1 := by
        cases hi : c i <;> cases hj : c j <;> simp_all [rowSign]
      rw [hc, neg_one_mul]

/-- The simultaneous skew-adjoint, positive-grading and noncompact
conditions defining `𝔲 ∩ 𝔭` for the paired orthogonal form. -/
def positiveNoncompactMatrices (opp : J → J) (a : J → ℝ) (c : J → Bool) :
    Submodule ℂ (Matrix J J ℂ) where
  carrier := {M | (∀ i j, M (opp j) (opp i) = -M i j) ∧
    (∀ i j, ¬ a j < a i → M i j = 0) ∧ (∀ i j, c i = c j → M i j = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro M N hM hN
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [Matrix.add_apply, hM.1, hN.1, neg_add]
    · simp only [Matrix.add_apply, hM.2.1 i j hij, hN.2.1 i j hij, zero_add]
    · simp only [Matrix.add_apply, hM.2.2 i j hij, hN.2.2 i j hij, zero_add]
  smul_mem' := by
    intro z M hM
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [Matrix.smul_apply, hM.1, smul_neg]
    · simp only [Matrix.smul_apply, hM.2.1 i j hij, smul_zero]
    · simp only [Matrix.smul_apply, hM.2.2 i j hij, smul_zero]

theorem mem_positiveNoncompactMatrices_iff (opp : J → J) (ho : Function.Involutive opp)
    (a : J → ℝ) (c : J → Bool) (M : Matrix J J ℂ) :
    M ∈ positiveNoncompactMatrices opp a c ↔
      M ∈ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp) ∧
        (∀ i j, ¬ a j < a i → M i j = 0) ∧ matrixTheta c M = -M := by
  rw [mem_orthogonalPairingLieAlgebra_iff opp ho, matrixTheta_eq_neg_iff]
  rfl

/-- Adjoint action of an actual antisymmetric Cartan diagonal on the
noncompact nilradical. -/
def nilradicalCartanAction (opp : J → J) (a : J → ℝ) (c : J → Bool)
    (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i) :
    Module.End ℂ (positiveNoncompactMatrices opp a c) where
  toFun M := ⟨fun i j ↦ (d i - d j) * M.val i j, by
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · change (d (opp j) - d (opp i)) * M.val (opp j) (opp i) = -((d i - d j) * M.val i j)
      rw [hd, hd, M.property.1]
      ring
    · change (d i - d j) * M.val i j = 0
      rw [M.property.2.1 i j hij, mul_zero]
    · change (d i - d j) * M.val i j = 0
      rw [M.property.2.2 i j hij, mul_zero]⟩
  map_add' M N := by
    apply Subtype.ext
    ext i j
    change (d i - d j) * (M.val i j + N.val i j) =
      (d i - d j) * M.val i j + (d i - d j) * N.val i j
    ring
  map_smul' z M := by
    apply Subtype.ext
    ext i j
    change (d i - d j) * (z * M.val i j) = z * ((d i - d j) * M.val i j)
    ring

theorem nilradicalCartanAction_eq_bracket (opp : J → J) (a : J → ℝ) (c : J → Bool)
    (d : J → ℂ) (hd : ∀ i, d (opp i) = -d i) (M : positiveNoncompactMatrices opp a c) :
    (nilradicalCartanAction opp a c d hd M).val =
      Matrix.diagonal d * M.val - M.val * Matrix.diagonal d := by
  ext i j
  change (d i - d j) * M.val i j = (Matrix.diagonal d * M.val - M.val * Matrix.diagonal d) i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

end ClassicalFPP.SectionSix
