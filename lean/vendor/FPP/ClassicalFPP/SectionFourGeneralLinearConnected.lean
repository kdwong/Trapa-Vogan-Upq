import SharedGK.Modules.Basic
import LieGroups.LinearLieAlgebra
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The actual complex general linear matrix group is path connected. -/

noncomputable section
open Matrix Polynomial Topology
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix.GeneralLinearGroup (Fin n) ℂ

private def generalLinearLine (g : G) (z : ℂ) : M := 1 + z • (g.val - 1)

private def generalLinearLineDet (g : G) : Polynomial ℂ :=
  Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
    (Polynomial.X : Polynomial ℂ) •
      (g.val - 1).map (Polynomial.C : ℂ →+* Polynomial ℂ))

private theorem generalLinearLineDet_eval (g : G) (z : ℂ) :
    (generalLinearLineDet n g).eval z = (generalLinearLine n g z).det := by
  change (Polynomial.evalRingHom z)
    (((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) •
        (g.val - 1).map (Polynomial.C : ℂ →+* Polynomial ℂ)).det) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [generalLinearLine, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
  · simp [generalLinearLine, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, hij]
    ring

/-- Every complex invertible matrix is joined to the identity in the
original matrix topology. The determinant vanishes at only finitely many
points of the complex affine line through the two matrices. -/
theorem generalLinearComplex_joined_one (g : G) : Joined (1 : G) g := by
  let p := generalLinearLineDet n g
  have hp0 : p.eval 0 = 1 := by
    rw [generalLinearLineDet_eval]
    simp [generalLinearLine]
  have hp1 : p.eval 1 = g.val.det := by
    rw [generalLinearLineDet_eval]
    simp [generalLinearLine]
  have hp : p ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at hp0
    exact zero_ne_one hp0
  let S : Set ℂ := {z | ¬p.IsRoot z}
  have hS : IsPathConnected S := by
    apply (Polynomial.finite_setOfPred_isRoot hp).countable.isPathConnected_compl_of_one_lt_rank
    rw [Complex.rank_real_complex]
    norm_num
  have h0 : (0 : ℂ) ∈ S := by
    change ¬p.eval 0 = 0
    rw [hp0]
    exact one_ne_zero
  have h1 : (1 : ℂ) ∈ S := by
    change ¬p.eval 1 = 0
    rw [hp1]
    exact g.det_ne_zero
  let f : S → G := fun z ↦ Matrix.GeneralLinearGroup.mk''
    (generalLinearLine n g z.val)
    (isUnit_iff_ne_zero.mpr (by
      have hz : p.eval z.val ≠ 0 := z.property
      exact (generalLinearLineDet_eval n g z.val) ▸ hz))
  have hf : Continuous f := by
    apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    change Continuous (fun z : S ↦ generalLinearLine n g z.val)
    unfold generalLinearLine
    fun_prop
  have he0 : f ⟨0, h0⟩ = 1 := by
    apply Units.ext
    change generalLinearLine n g 0 = 1
    simp [generalLinearLine]
  have he1 : f ⟨1, h1⟩ = g := by
    apply Units.ext
    change generalLinearLine n g 1 = g.val
    simp [generalLinearLine]
  have hj := ((joinedIn_iff_joined h0 h1).mp (hS.joinedIn 0 h0 1 h1)).map hf
  exact he0 ▸ he1 ▸ hj

/-- Path connectedness holds in every rank, including rank zero. -/
theorem pathConnectedSpace_generalLinearComplex : PathConnectedSpace G where
  nonempty := ⟨1⟩
  joined g h := (generalLinearComplex_joined_one n g).symm.trans
    (generalLinearComplex_joined_one n h)

/-- The actual complex general linear group is connected. -/
theorem connectedSpace_generalLinearComplex : ConnectedSpace G := by
  letI := pathConnectedSpace_generalLinearComplex n
  infer_instance

end ClassicalFPP.SectionFour
