import SharedGK.Modules.Basic
import ClassicalFPP.ClassicalGroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix

noncomputable section

open Module
open scoped TensorProduct DualNumber

namespace ClassicalFPP

variable {C : Type*} [CommRing C] [Bialgebra ℂ C]

private def tangentPoint (D : AlgebraicGroupLieAlgebra ℂ C) : C →ₐ[ℂ] DualNumber ℂ where
  toFun x := ⟨Coalgebra.counit x, tangentFunctional C D x⟩
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp [tangentFunctional])
  map_add' x y := TrivSqZeroExt.ext (map_add (Coalgebra.counit : C →ₗ[ℂ] ℂ) x y)
    (map_add (tangentFunctional C D) x y)
  map_mul' x y := TrivSqZeroExt.ext ((Bialgebra.counitAlgHom ℂ C).map_mul x y) (by
    change Coalgebra.counit (D.val (x * y)) =
      Coalgebra.counit x * Coalgebra.counit (D.val y) +
        Coalgebra.counit (D.val x) * Coalgebra.counit y
    rw [D.val.leibniz]
    simp only [smul_eq_mul, map_add, ← Bialgebra.counitAlgHom_apply, map_mul]
    rw [mul_comm (Bialgebra.counitAlgHom ℂ C y)])
  commutes' c := TrivSqZeroExt.ext ((Bialgebra.counitAlgHom ℂ C).commutes c)
    (by change tangentFunctional C D (algebraMap ℂ C c) = 0; simp [tangentFunctional])

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ C V]

private theorem toMatrix_coactComponent (b : Basis ι ℂ V) (t : C →ₗ[ℂ] ℂ) :
    LinearMap.toMatrix b b (TauCeti.Comodule.coactComponent t) =
      (TauCeti.Comodule.coefficientMatrix (C := C) b).map t := by
  ext i j
  rw [LinearMap.toMatrix_apply, TauCeti.Comodule.coactComponent_apply,
    TauCeti.Comodule.coact_basis_eq_sum_coefficientMatrix]
  simp [Finsupp.single_apply, eq_comm]

/-- The differential of the determinant character of a rational
representation is the trace of its differentiated action. -/
theorem tangent_det_coefficientMatrix (b : Basis ι ℂ V) (D : AlgebraicGroupLieAlgebra ℂ C) :
    tangentFunctional C D (Matrix.det (TauCeti.Comodule.coefficientMatrix (C := C) b)) =
      LinearMap.trace ℂ V (TauCeti.Comodule.coactComponent (tangentFunctional C D)) := by
  let t := tangentFunctional C D
  let M := TauCeti.Comodule.coefficientMatrix (C := C) b
  let e := tangentPoint D
  let N := (M.map t).map (algebraMap ℂ (DualNumber ℂ))
  have hf (x : C) : (e x).fst = Coalgebra.counit x := rfl
  have hg (x : C) : (e x).snd = t x := rfl
  have hM : M.map e = 1 + (ε : DualNumber ℂ) • N := by
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · simp [hf, M, N, Matrix.one_apply, apply_ite, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [hg, N, Matrix.one_apply, apply_ite, TrivSqZeroExt.algebraMap_eq_inl]
  have hdet : e M.det = (1 : DualNumber ℂ) + N.trace * ε := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hM, Matrix.det_one_add_smul]
    simp
  rw [LinearMap.trace_eq_matrix_trace ℂ b, toMatrix_coactComponent]
  change t M.det = (M.map t).trace
  have h := congrArg TrivSqZeroExt.snd hdet
  change t M.det = ((1 : DualNumber ℂ) + N.trace * ε).snd at h
  rw [h]
  simp [N, Matrix.trace, TrivSqZeroExt.fst_sum, TrivSqZeroExt.algebraMap_eq_inl]

end ClassicalFPP
