import SharedGK.Modules.Basic
import ClassicalFPP.RationalTangent
import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {B X V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  [TauCeti.Comodule ℂ B X] [TauCeti.Comodule ℂ B V] [FiniteDimensional ℂ V]

set_option maxHeartbeats 650000 in
/-- The trace of a covariant action is an invariant linear functional. -/
theorem trace_rational (r : X →ₗ[ℂ] Module.End ℂ V)
    (hr : ∀ x v, coact (C := B) (r x v) =
      (TensorProduct.lift r).rTensor B
        (tensorCombine (coact (C := B) x ⊗ₜ[ℂ] coact (C := B) v))) (x : X) :
    let t := (LinearMap.trace ℂ V).comp r
    (t.rTensor B) (coact (C := B) x) = t x ⊗ₜ[ℂ] (1 : B) := by
  classical
  let b := Module.finBasis ℂ V
  let S := coefficientMatrix (C := B) b
  let J := S.map (HopfAlgebra.antipode ℂ)
  let D := (LinearMap.toMatrix b b).toLinearMap.comp r
  let T : X ⊗[ℂ] B →ₗ[ℂ] Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) B :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun y c ↦ c • (D y).map (algebraMap ℂ B))
      (by intro y z c; simp [Matrix.map_add, smul_add])
      (by
        intro a y c
        ext i j
        simp only [map_smul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
        rw [Algebra.smul_def, mul_left_comm])
      (by intro y c d; simp [add_smul])
      (by
        intro a y c
        ext i j
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        rw [Algebra.smul_def, Algebra.smul_def, mul_assoc])
  let p (i : Fin (Module.finrank ℂ V)) :=
    (TensorProduct.lid ℂ B).toLinearMap.comp ((b.coord i).rTensor B)
  have hp (i) (v : V) (c : B) : p i (v ⊗ₜ[ℂ] c) = (b.coord i v) • c := by
    simp [p]
  have hS (j) : coact (C := B) (b j) = ∑ i, b i ⊗ₜ[ℂ] S i j :=
    coact_basis_eq_sum_coefficientMatrix b j
  have hD (x : X) (i j) : D x i j = b.coord i (r x (b j)) := by
    simp [D, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  have hleft (x : X) (i j) :
      p i (coact (C := B) (r x (b j))) = (S * (D x).map (algebraMap ℂ B)) i j := by
    have e : r x (b j) = ∑ k, D x k j • b k := by
      simp only [hD, Module.Basis.coord_apply, b.sum_repr]
    rw [e, map_sum, map_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, map_smul, hS, map_sum, Matrix.map_apply]
    have hsum : ∑ l, p i (b l ⊗ₜ[ℂ] S l k) = S i k := by
      rw [Finset.sum_eq_single i]
      · simp [hp, Module.Basis.coord_apply]
      · intro l _ hl
        simp [hp, Module.Basis.coord_apply, Finsupp.single_eq_of_ne (Ne.symm hl)]
      · simp
    rw [hsum, Algebra.smul_def, mul_comm]
  have hright (z : X ⊗[ℂ] B) (i j) :
      p i ((TensorProduct.lift r).rTensor B
        (tensorCombine (z ⊗ₜ[ℂ] coact (C := B) (b j)))) = (T z * S) i j := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp [TensorProduct.add_tmul, add_mul, hz, hw]
    | tmul y c =>
      rw [hS, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul, TensorProduct.lift.tmul,
        hp, T, LinearMap.mk₂_apply, Matrix.smul_apply, Matrix.map_apply, hD, smul_eq_mul]
      rw [Algebra.smul_def]
      ring
  have he : T (coact (C := B) x) * S = S * (D x).map (algebraMap ℂ B) := by
    ext i j
    rw [← hright, ← hleft, hr]
  have hSJ : S * J = 1 := coefficientMatrix_mul_map_antipode b
  have hJS : J * S = 1 := map_antipode_mul_coefficientMatrix b
  have hconj : T (coact (C := B) x) = S * (D x).map (algebraMap ℂ B) * J := by
    rw [← he, Matrix.mul_assoc, hSJ, mul_one]
  let t := (LinearMap.trace ℂ V).comp r
  have ht (y : X) : (D y).trace = t y := (LinearMap.trace_eq_matrix_trace ℂ b (r y)).symm
  have hmap (y : X) : ((D y).map (algebraMap ℂ B)).trace = algebraMap ℂ B (t y) := by
    rw [← ht]
    simp [Matrix.trace, ← map_sum]
  have htrace (z : X ⊗[ℂ] B) : (T z).trace = (TensorProduct.lid ℂ B) (t.rTensor B z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp [Matrix.trace_add, hz, hw]
    | tmul y c =>
      change (c • (D y).map (algebraMap ℂ B)).trace = t y • c
      rw [Matrix.trace_smul, hmap, smul_eq_mul, Algebra.smul_def, mul_comm]
  apply (TensorProduct.lid ℂ B).injective
  rw [← htrace, hconj, Matrix.trace_mul_comm _ J, ← Matrix.mul_assoc, hJS, one_mul]
  change ((D x).map (algebraMap ℂ B)).trace = t x • (1 : B)
  rw [hmap, Algebra.algebraMap_eq_smul_one]

end ClassicalFPP.RationalComodule

