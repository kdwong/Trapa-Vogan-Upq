import ClassicalFPP.SectionFourSymmetricDeterminant
import ClassicalFPP.SectionFourSymplecticRadical
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The common determinant character on the actual symplectic Levi group. -/

noncomputable section
open scoped BigOperators

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [LinearOrder I]

def symplecticLeviGroupMatrix (g : Matrix.GeneralLinearGroup I ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose

theorem symplecticLeviGroupMatrix_mem (g : Matrix.GeneralLinearGroup I ℂ) :
    symplecticLeviGroupMatrix g ∈ Matrix.symplecticGroup I ℂ := by
  rw [SymplecticGroup.mem_iff]
  simp only [symplecticLeviGroupMatrix, Matrix.J, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_transpose,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, ← Matrix.transpose_mul,
    g.mul_inv, Matrix.transpose_one, neg_zero]

def symplecticLeviGroup : Matrix.GeneralLinearGroup I ℂ →* Matrix.symplecticGroup I ℂ where
  toFun g := ⟨symplecticLeviGroupMatrix g, symplecticLeviGroupMatrix_mem g⟩
  map_one' := by
    apply Subtype.ext
    simp [symplecticLeviGroupMatrix, Matrix.fromBlocks_one]
  map_mul' g h := by
    apply Subtype.ext
    simp [symplecticLeviGroupMatrix, Units.val_mul, mul_inv_rev, Matrix.transpose_mul,
      Matrix.fromBlocks_multiply]

theorem symplecticUpper_group_conjugation (g : Matrix.GeneralLinearGroup I ℂ)
    (B : symmetricMatrices I) :
    symplecticLeviGroupMatrix g * (symplecticUpper B).val * symplecticLeviGroupMatrix g⁻¹ =
      (symplecticUpper (symmetricCongruence g.val B)).val := by
  simp [symplecticLeviGroupMatrix, symplecticUpper, symmetricCongruence,
    Matrix.fromBlocks_multiply]

def symplecticUpperGroupAction (g : Matrix.GeneralLinearGroup I ℂ) :
    Module.End ℂ (symplecticUpperSpace I) :=
  (symplecticUpperEquiv (I := I)).toLinearMap.comp
    ((symmetricCongruence g.val).comp (symplecticUpperEquiv (I := I)).symm.toLinearMap)

theorem symplecticUpperGroupAction_val (g : Matrix.GeneralLinearGroup I ℂ)
    (X : symplecticUpperSpace I) :
    (symplecticUpperGroupAction g X).val.val =
      symplecticLeviGroupMatrix g * X.val.val * symplecticLeviGroupMatrix g⁻¹ := by
  let E := symplecticUpperEquiv (I := I)
  obtain ⟨B, rfl⟩ := E.surjective X
  change (symplecticUpper (symmetricCongruence g.val (E.symm (E B)))).val =
    symplecticLeviGroupMatrix g * (symplecticUpper B).val * symplecticLeviGroupMatrix g⁻¹
  rw [E.symm_apply_apply]
  exact (symplecticUpper_group_conjugation g B).symm

def symplecticUpperGroupRepresentation :
    Matrix.GeneralLinearGroup I ℂ →* Module.End ℂ (symplecticUpperSpace I) where
  toFun := symplecticUpperGroupAction
  map_one' := by
    apply LinearMap.ext
    intro X
    simp [symplecticUpperGroupAction, symmetricCongruence_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro X
    simp [symplecticUpperGroupAction, Units.val_mul, symmetricCongruence_mul]

theorem symplecticUpperGroupAction_determinant (g : Matrix.GeneralLinearGroup I ℂ) :
    LinearMap.det (symplecticUpperGroupAction g) = Matrix.det g.val ^ (Fintype.card I + 1) := by
  rw [symplecticUpperGroupAction, LinearMap.det_conj, symmetricCongruence_determinant]

theorem folded_symplectic_group_character {d e : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin d) ℂ) (h : Matrix.GeneralLinearGroup (Fin e) ℂ) :
    Matrix.det g.val ^ e * Matrix.det h.val ^ d *
        LinearMap.det (symplecticUpperGroupAction g) * LinearMap.det (symplecticUpperGroupAction h) =
      (Matrix.det g.val * Matrix.det h.val) ^ (d + e + 1) := by
  change Matrix.det g.val ^ e * Matrix.det h.val ^ d *
      LinearMap.det ((symplecticUpperEquiv (I := Fin d)).toLinearMap.comp
        ((symmetricCongruence g.val).comp (symplecticUpperEquiv (I := Fin d)).symm.toLinearMap)) *
      LinearMap.det ((symplecticUpperEquiv (I := Fin e)).toLinearMap.comp
        ((symmetricCongruence h.val).comp (symplecticUpperEquiv (I := Fin e)).symm.toLinearMap)) = _
  rw [LinearMap.det_conj, LinearMap.det_conj]
  exact folded_common_determinant_character g.val h.val

end ClassicalFPP.SectionFour
