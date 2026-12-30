import ClassicalFPP.SectionFourConnectedEnvelopingCenter
import ClassicalFPP.SectionFourHomDifferential
import ClassicalFPP.SectionFourDefiningComodule
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Permutation conjugation fixes the full general linear enveloping centre.
The proof uses the genuine rational endomorphism action and connectedness. -/

noncomputable section
open Matrix LieAlgebra TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "V" => Fin n → ℂ
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ M
local notation "Points" => WithConv (A →ₐ[ℂ] ℂ)
local notation "e" => (LinearMap.toMatrixAlgEquiv' : Module.End ℂ V ≃ₐ[ℂ] M)

private def nativeDefining : TauCeti.Comodule ℂ A V :=
  definingMatrixComodule (compactUniversalGeneralLinear n).val
    (fun i j ↦ by
      have h := congrArg (fun T ↦ T i j) (compactUniversalGeneralLinear_comul_matrix n)
      simpa only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h)
    (fun i j ↦ by
      have h := congrArg (fun T ↦ T i j) (compactUniversalGeneralLinear_counit_matrix n)
      simpa only [Matrix.map_apply, Bialgebra.counitAlgHom_apply, Matrix.one_apply] using h)

private theorem nativeDefining_coefficients :
    rationalDefiningCoefficientMatrix (nativeDefining n) = (compactUniversalGeneralLinear n).val :=
  definingMatrixComodule_coefficients _ _ _

private theorem nativeDefining_point (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    rationalDefiningPointMatrix (nativeDefining n) (originalCompactGeneralLinearPoint n g) = g.val := by
  rw [rationalDefiningPointMatrix_eq, nativeDefining_coefficients,
    ← compactGeneralLinearHopfEquiv_matrix]
  ext i j
  change (originalCompactGeneralLinearPoint n g).ofConv
    ((compactGeneralLinearHopfEquiv n) (TauCeti.GeneralLinear.genericMatrix ℂ n i j)) = _
  rw [originalCompactGeneralLinearPoint_apply, BialgEquiv.symm_apply_apply,
    generalLinearComplexPoint_matrix]

private abbrev matrixConjugation : TauCeti.Comodule ℂ A M :=
  transport (homComodule (nativeDefining n) (nativeDefining n)
    (compactCoordinateAlgebraicPointsSeparate n)) (e).symm.toLinearEquiv

private theorem matrixConjugation_point (p : Points) (X : M) :
    atPoint p.ofConv (matrixConjugation n) X =
      rationalDefiningPointMatrix (nativeDefining n) p * X *
        rationalDefiningPointMatrix (nativeDefining n) p⁻¹ := by
  let c := homComodule (nativeDefining n) (nativeDefining n)
    (compactCoordinateAlgebraicPointsSeparate n)
  letI := c
  letI := matrixConjugation n
  have h := atPoint_natural p.ofConv (e).symm.toLinearEquiv.toLinearMap
    (transportHom c (e).symm.toLinearEquiv).map_coact X
  change atPoint p.ofConv c ((e).symm X) = (e).symm (atPoint p.ofConv (matrixConjugation n) X) at h
  apply (e).symm.injective
  rw [← h]
  change atPoint p.ofConv c ((e).symm X) =
    (e).symm (e (atPoint p.ofConv (nativeDefining n)) * X * e (atPoint (p⁻¹).ofConv (nativeDefining n)))
  rw [map_mul, map_mul, (e).symm_apply_apply, (e).symm_apply_apply]
  apply LinearMap.ext
  intro v
  exact homComodule_atPoint (nativeDefining n) (nativeDefining n)
    (compactCoordinateAlgebraicPointsSeparate n) p ((e).symm X) v

private theorem matrixConjugation_lie (p : Points) (X Y : M) :
    atPoint p.ofConv (matrixConjugation n) ⁅X, Y⁆ =
      ⁅atPoint p.ofConv (matrixConjugation n) X, atPoint p.ofConv (matrixConjugation n) Y⁆ := by
  let B := rationalDefiningPointMatrix (nativeDefining n)
  have hba : B p⁻¹ * B p = 1 := by
    rw [← map_mul B]
    exact (congrArg B (inv_mul_cancel p)).trans B.map_one
  have hm (X Y : M) : (B p * X * B p⁻¹) * (B p * Y * B p⁻¹) = B p * (X * Y) * B p⁻¹ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (B p⁻¹) (B p), hba, Matrix.one_mul]
  rw [matrixConjugation_point, matrixConjugation_point, matrixConjugation_point]
  change B p * (X * Y - Y * X) * B p⁻¹ = _
  change _ = (B p * X * B p⁻¹) * (B p * Y * B p⁻¹) - (B p * Y * B p⁻¹) * (B p * X * B p⁻¹)
  rw [Matrix.mul_sub, Matrix.sub_mul, hm, hm]

private theorem matrixConjugation_bracket : EnvelopingCoaction.PreservesBracket (matrixConjugation n) := by
  letI := matrixConjugation n
  letI := tensor ℂ A M M
  let L := TensorProduct.lift (LieAlgebra.ad ℂ M).toLinearMap
  have hcol : L.rTensor A ∘ₗ (tensor ℂ A M M).coact = (matrixConjugation n).coact ∘ₗ L := by
    apply colinear_of_algebraicPoints (compactCoordinateAlgebraicPointsSeparate n)
    intro p z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul X Y =>
      rw [atPoint_tensor p (matrixConjugation n) (matrixConjugation n) X Y]
      exact (matrixConjugation_lie n (toConv p) X Y).symm
  intro X Y
  exact (LinearMap.congr_fun hcol (X ⊗ₜ[ℂ] Y)).symm

private theorem matrixConjugation_differential (D : AlgebraicGroupLieAlgebra ℂ A) :
    ∃ a : M, ∀ X : M,
      LinearMap.tensorComponent (tangentFunctional A D) ((matrixConjugation n).coact X) = ⁅a, X⁆ := by
  let E := nativeDefining n
  let c := homComodule E E (compactCoordinateAlgebraicPointsSeparate n)
  letI := E
  letI := c
  letI := matrixConjugation n
  let a := e (coactComponent (tangentFunctional A D) : Module.End ℂ V)
  refine ⟨a, fun X ↦ ?_⟩
  have h := differential_natural D (transportHom c (e).symm.toLinearEquiv) X
  change coactComponent (tangentFunctional A D) ((e).symm X) =
    (e).symm (coactComponent (tangentFunctional A D) X) at h
  apply (e).symm.injective
  change (e).symm (coactComponent (tangentFunctional A D) X) = (e).symm (a * X - X * a)
  rw [← h, map_sub, map_mul, map_mul]
  have ha : (e).symm a = (coactComponent (tangentFunctional A D) : Module.End ℂ V) := (e).symm_apply_apply _
  rw [ha]
  apply LinearMap.ext
  intro v
  exact rationalEndomorphism_differential E (compactCoordinateAlgebraicPointsSeparate n) D ((e).symm X) v

private def pointEnveloping (p : A →ₐ[ℂ] ℂ) : U →ₐ[ℂ] U :=
  (Algebra.TensorProduct.rid ℂ ℂ U).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ U) p).comp
      (EnvelopingCoaction.algebraMap (matrixConjugation n) (matrixConjugation_bracket n)))

private theorem pointEnveloping_apply (p : A →ₐ[ℂ] ℂ) (u : U) :
    pointEnveloping n p u =
      atPoint p (EnvelopingCoaction.comodule (matrixConjugation n) (matrixConjugation_bracket n)) u := by
  let F := (Algebra.TensorProduct.rid ℂ ℂ U).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℂ U) p)
  have he : F.toLinearMap = LinearMap.tensorComponent p.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    change (Algebra.TensorProduct.rid ℂ ℂ U) (a ⊗ₜ[ℂ] p b) = _
    rw [Algebra.TensorProduct.rid_tmul, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply]
  exact LinearMap.congr_fun he
    (EnvelopingCoaction.algebraMap (matrixConjugation n) (matrixConjugation_bracket n) u)

/-- Every conjugation by an actual invertible complex matrix fixes the
full enveloping centre. -/
theorem matrixInner_envelopingCenter_fixed
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (φ : M →ₗ⁅ℂ⁆ M) (hφ : ∀ X, φ X = g.val * X * (g⁻¹).val)
    (z : Subalgebra.center ℂ U) :
    TauCeti.UniversalEnvelopingAlgebra.map ℂ φ z.val = z.val := by
  letI := matrixConjugation n
  letI := EnvelopingCoaction.comodule (matrixConjugation n) (matrixConjugation_bracket n)
  let p := (originalCompactGeneralLinearPoint n g).ofConv
  have he : TauCeti.UniversalEnvelopingAlgebra.map ℂ φ = pointEnveloping n p := by
    apply EnvelopingCoaction.algHom_ext_ι
    intro X
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, pointEnveloping_apply]
    have h := atPoint_natural p
      (EnvelopingCoaction.generatorHom (matrixConjugation n) (matrixConjugation_bracket n)).toLinearMap
      (EnvelopingCoaction.generatorHom (matrixConjugation n) (matrixConjugation_bracket n)).map_coact X
    change atPoint p (EnvelopingCoaction.comodule (matrixConjugation n) (matrixConjugation_bracket n))
      (UniversalEnvelopingAlgebra.ι ℂ X) =
        UniversalEnvelopingAlgebra.ι ℂ (atPoint p (matrixConjugation n) X) at h
    rw [h]
    congr 1
    rw [matrixConjugation_point, nativeDefining_point,
      ← map_inv (originalCompactGeneralLinearPoint n) g, nativeDefining_point, hφ]
  rw [he, pointEnveloping_apply]
  exact originalCompact_envelopingCenter_fixed n (matrixConjugation n)
    (matrixConjugation_bracket n) (matrixConjugation_differential n) z p

/-- Simultaneous reindexing acts identically on the entire general linear
enveloping centre. No semisimplicity hypothesis is imposed. -/
theorem matrixPermutation_envelopingCenter_fixed (σ : Equiv.Perm (Fin n))
    (z : Subalgebra.center ℂ U) :
    TauCeti.UniversalEnvelopingAlgebra.map ℂ (Matrix.reindexLieEquiv σ).toLieHom z.val = z.val := by
  let g : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    { val := (σ⁻¹).permMatrix ℂ
      inv := σ.permMatrix ℂ
      val_inv := by rw [← Matrix.permMatrix_mul]; simp
      inv_val := by rw [← Matrix.permMatrix_mul]; simp }
  apply matrixInner_envelopingCenter_fixed n g
  intro X
  ext i j
  change (Matrix.reindexLieEquiv σ X) i j = (g.val * X * (g⁻¹).val) i j
  simp only [g, Units.val_mk, Units.inv_mk, Matrix.reindexLieEquiv_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]
  rfl

end ClassicalFPP.SectionFour
