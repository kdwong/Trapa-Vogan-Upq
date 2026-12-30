import ClassicalFPP.PairTensor
import ClassicalFPP.PairFiniteDual
import ClassicalFPP.RegularHomTranslation
import Mathlib.LinearAlgebra.TensorProduct.Basis

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local reducible] Langlands.HarishChandra.ofActions

universe u

variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] (hC : AlgebraicPointsSeparate C) (T U : Representations.{u} P)

set_option backward.isDefEq.respectTransparency false in
/-- A tensor coordinate has matrix coefficient equal to the product of the matrix
coefficients of its two coordinates. -/
theorem matrixCoefficient_tensorBasis {I J : Type*}
    (b : Module.Basis I ℂ T.V) (c : Module.Basis J ℂ U.V) (i : I) (j : J)
    (t : T.V) (u : U.V) :
    let _ := T.coaction
    let _ := U.coaction
    let _ : TauCeti.Comodule ℂ C (T.V ⊗[ℂ] U.V) := (tensorProduct T U hC).coaction
    matrixCoefficient (C := C) ((b.tensorProduct c).coord (i, j)) (t ⊗ₜ[ℂ] u) =
      matrixCoefficient (C := C) (b.coord i) t * matrixCoefficient (C := C) (c.coord j) u := by
  let _ := T.coaction
  let _ := U.coaction
  let _ : TauCeti.Comodule ℂ C (T.V ⊗[ℂ] U.V) := (tensorProduct T U hC).coaction
  apply hC
  intro p
  let q : WithConv (C →ₐ[ℂ] ℂ) := toConv p
  change q.ofConv (matrixCoefficient (C := C) ((b.tensorProduct c).coord (i, j)) (t ⊗ₜ[ℂ] u)) =
    q.ofConv (matrixCoefficient (C := C) (b.coord i) t * matrixCoefficient (C := C) (c.coord j) u)
  rw [map_mul, matrixCoefficient_atPoint (tensorProduct T U hC).coaction,
    matrixCoefficient_atPoint T.coaction, matrixCoefficient_atPoint U.coaction]
  rw [tensorProduct_coaction]
  change (b.tensorProduct c).coord (i, j)
      (atPoint q.ofConv (tensor ℂ C T.V U.V) (t ⊗ₜ[ℂ] u)) =
    b.coord i (atPoint q.ofConv T.coaction t) * c.coord j (atPoint q.ofConv U.coaction u)
  rw [atPoint_tensor q.ofConv T.coaction U.coaction]
  exact (Module.Basis.tensorProduct_repr_tmul_apply b c _ _ i j).trans (mul_comm _ _)

variable [FiniteDimensional ℂ T.V]

set_option backward.isDefEq.respectTransparency false in
/-- The matrix coefficients for a finite representation and its contragredient
give inverse matrices in the coordinate algebra. -/
theorem matrixCoefficient_dual_inverse {J : Type*} [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℂ T.V) (j k : J) :
    let _ := T.coaction
    let _ : TauCeti.Comodule ℂ C (Module.Dual ℂ T.V) := (finiteDualModule hC T).coaction
    ∑ i, matrixCoefficient (C := C) (b.coord j) (b i) *
      matrixCoefficient (C := C) (b.dualBasis.coord k) (b.coord i) =
    b.coord j (b k) • (1 : C) := by
  let _ := T.coaction
  let _ : TauCeti.Comodule ℂ C (Module.Dual ℂ T.V) := (finiteDualModule hC T).coaction
  apply hC
  intro p
  let q : WithConv (C →ₐ[ℂ] ℂ) := toConv p
  let t := atPoint (q⁻¹).ofConv T.coaction (b k)
  let L := (b.coord j).comp (atPoint p T.coaction)
  have h₁ : L t = b.coord j (b k) := by
    change b.coord j (atPoint q.ofConv T.coaction (atPoint (q⁻¹).ofConv T.coaction (b k))) = _
    rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]
  calc
    _ = ∑ i, b.coord j (atPoint p T.coaction (b i)) * b.coord i t := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, matrixCoefficient_atPoint T.coaction q,
        matrixCoefficient_atPoint (finiteDualModule hC T).coaction q]
      change b.coord j (atPoint p T.coaction (b i)) *
        b.dualBasis.repr (atPoint q.ofConv (finiteDualModule hC T).coaction (b.coord i)) k = _
      rw [Module.Basis.dualBasis_repr, finiteDualModule_atPoint]
    _ = L t := by
      have h := congrArg L (b.sum_repr t)
      rw [map_sum] at h
      exact (Finset.sum_congr rfl (fun i _ ↦
        (mul_comm _ _).trans (map_smul L (b.coord i t) (b i)).symm)).trans h
    _ = _ := by rw [h₁, map_smul, map_one, smul_eq_mul, mul_one]

end ClassicalFPP.Representations
