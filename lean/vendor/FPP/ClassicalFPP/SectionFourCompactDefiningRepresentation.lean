import ClassicalFPP.SectionFourCompactCoordinateAlgebra
import ClassicalFPP.SectionFourDefiningComodule

/-! The rational defining representation of the original orthogonal
symplectic coordinate group, constructed from its universal matrix. -/

noncomputable section
open Matrix TauCeti.Comodule
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin r ⊕ Fin r

def compactComplexDefiningMatrix : Matrix Idx Idx A :=
  (compactSymplecticGenericMatrix r).map
    (Algebra.TensorProduct.includeRight : K →ₐ[ℝ] A)

theorem compactComplexDefiningMatrix_comul (i j : Idx) :
    Coalgebra.comul (R := ℂ) (compactComplexDefiningMatrix r i j) =
      ∑ l, compactComplexDefiningMatrix r i l ⊗ₜ[ℂ] compactComplexDefiningMatrix r l j := by
  change Coalgebra.comul (R := ℂ) ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix r i j) =
    ∑ l, ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix r i l) ⊗ₜ[ℂ]
      ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix r l j)
  rw [TensorProduct.comul_tmul, CommSemiring.comul_apply]
  let F : ((ℂ ⊗[ℂ] ℂ) ⊗[ℝ] (K ⊗[ℝ] K)) →ₗ[ℂ] A ⊗[ℂ] A :=
    (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℝ ℂ ℝ ℂ ℂ ℂ K K).toLinearMap
  change F (((1 : ℂ) ⊗ₜ[ℂ] 1) ⊗ₜ[ℝ]
      Coalgebra.comul (R := ℝ) (compactSymplecticGenericMatrix r i j)) = _
  rw [compactSymplecticGenericMatrix_comul r i j, TensorProduct.tmul_sum, map_sum F]
  apply Finset.sum_congr rfl
  intro l _
  rfl

theorem compactComplexDefiningMatrix_counit (i j : Idx) :
    Coalgebra.counit (R := ℂ) (compactComplexDefiningMatrix r i j) =
      if i = j then 1 else 0 := by
  change Coalgebra.counit (R := ℂ) ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix r i j) = _
  rw [TensorProduct.counit_tmul, compactSymplecticGenericMatrix_counit]
  by_cases hij : i = j <;> simp [hij]

theorem compactComplexDefiningMatrix_symplectic :
    (compactComplexDefiningMatrix r).transpose * Matrix.J (Fin r) A *
      compactComplexDefiningMatrix r = Matrix.J (Fin r) A := by
  have h := congrArg (fun M : Matrix Idx Idx K ↦
    M.map (Algebra.TensorProduct.includeRight : K →ₐ[ℝ] A))
      (compactSymplecticGenericMatrix_symplectic r)
  simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J,
    compactComplexDefiningMatrix] using h

theorem compactComplexDefiningMatrix_orthogonal :
    (compactComplexDefiningMatrix r).transpose * compactComplexDefiningMatrix r = 1 := by
  let f : K →ₐ[ℝ] A := Algebra.TensorProduct.includeRight
  have h1 : (1 : Matrix Idx Idx K).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
  have h := congrArg (fun M : Matrix Idx Idx K ↦ M.map f)
    (compactSymplecticGenericMatrix_orthogonal r)
  simpa only [Matrix.map_mul, Matrix.transpose_map, h1, compactComplexDefiningMatrix, f] using h

/-- The actual rational defining representation is constructed over the
original real coordinate Hopf algebra. No defining representation is
assumed as an additional input. -/
def compactSymplecticDefiningRepresentation : RationalRepresentation K (Idx → ℂ) :=
  definingMatrixComodule (compactComplexDefiningMatrix r)
    (compactComplexDefiningMatrix_comul r) (compactComplexDefiningMatrix_counit r)

theorem compactSymplecticDefiningRepresentation_coefficients :
    rationalDefiningCoefficientMatrix (compactSymplecticDefiningRepresentation r) =
      compactComplexDefiningMatrix r :=
  definingMatrixComodule_coefficients (compactComplexDefiningMatrix r)
    (compactComplexDefiningMatrix_comul r) (compactComplexDefiningMatrix_counit r)

/-- Complex compact points of the original coordinate group now have a
constructed symplectic matrix action, using the original rational coaction. -/
def compactSymplecticDefiningPoints :
    WithConv (A →ₐ[ℂ] ℂ) →* symplecticComplexCompact (I := Fin r) :=
  rationalSymplecticDefiningPoints (compactSymplecticDefiningRepresentation r)
    (by rw [compactSymplecticDefiningRepresentation_coefficients]
        exact compactComplexDefiningMatrix_symplectic r)
    (by rw [compactSymplecticDefiningRepresentation_coefficients]
        exact compactComplexDefiningMatrix_orthogonal r)

theorem compactSymplecticDefiningPoints_matrix (p : WithConv (A →ₐ[ℂ] ℂ)) :
    (compactSymplecticDefiningPoints r p).val.val =
      (compactComplexDefiningMatrix r).map p.ofConv := by
  change rationalDefiningPointMatrix (compactSymplecticDefiningRepresentation r) p = _
  rw [rationalDefiningPointMatrix_eq, compactSymplecticDefiningRepresentation_coefficients]

/-- The original constructed defining representation is faithful on all
complex algebraic points of the compact coordinate group. -/
theorem compactSymplecticDefiningPoints_injective :
    Function.Injective (compactSymplecticDefiningPoints r) := by
  intro p q hpq
  let ζ (p : WithConv (A →ₐ[ℂ] ℂ)) : K →ₐ[ℝ] ℂ :=
    (p.ofConv.restrictScalars ℝ).comp (Algebra.TensorProduct.includeRight : K →ₐ[ℝ] A)
  have hm := congrArg (fun g : symplecticComplexCompact (I := Fin r) ↦ g.val.val) hpq
  rw [compactSymplecticDefiningPoints_matrix, compactSymplecticDefiningPoints_matrix] at hm
  have hζ : ζ p = ζ q := compactSymplecticCoordinate_ext r (by
    ext i j
    exact congrArg (fun M : Matrix Idx Idx ℂ ↦ M i j) hm)
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z a =>
    have ht : p.ofConv ((1 : ℂ) ⊗ₜ[ℝ] a) = q.ofConv ((1 : ℂ) ⊗ₜ[ℝ] a) :=
      AlgHom.congr_fun hζ a
    have hz : z ⊗ₜ[ℝ] a = (algebraMap ℂ A z) * ((1 : ℂ) ⊗ₜ[ℝ] a) := by
      change z ⊗ₜ[ℝ] a = (z ⊗ₜ[ℝ] (1 : K)) * ((1 : ℂ) ⊗ₜ[ℝ] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hz, map_mul, map_mul, p.ofConv.commutes, q.ofConv.commutes, ht]

end ClassicalFPP.SectionFour
