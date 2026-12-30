import ClassicalFPP.CoordinateConjugation
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open scoped ComplexConjugate TensorProduct

namespace ClassicalFPP.CoordinateConjugation

variable (A₀ : Type*) [CommRing A₀] [HopfAlgebra ℝ A₀]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "cAlg" =>
  Algebra.TensorProduct.congr Complex.conjAe (AlgEquiv.refl : A₀ ≃ₐ[ℝ] A₀)

private theorem complexAlg_involutive (x : A) : cAlg (cAlg x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z a => simp [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]

private def complexEquiv : A ≃ₛₗ[starRingEnd ℂ] A where
  toEquiv := (cAlg).toEquiv
  map_add' := map_add cAlg
  map_smul' z x := by
    change cAlg (z • x) = conj z • cAlg x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul w a =>
      simp [TensorProduct.smul_tmul', Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, smul_eq_mul]

@[simp] private theorem complexEquiv_tmul (z : ℂ) (a : A₀) :
    complexEquiv A₀ (z ⊗ₜ[ℝ] a) = conj z ⊗ₜ[ℝ] a := rfl

private theorem complexEquiv_counit (x : A) :
    Coalgebra.counit (R := ℂ) (complexEquiv A₀ x) =
      conj (Coalgebra.counit (R := ℂ) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z a =>
    simp [TensorProduct.counit_tmul, Algebra.smul_def]

private theorem complexEquiv_comul (x : A) :
    Coalgebra.comul (R := ℂ) (complexEquiv A₀ x) =
      TensorProduct.congr (complexEquiv A₀) (complexEquiv A₀)
        (Coalgebra.comul (R := ℂ) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z a =>
    rw [complexEquiv_tmul, TensorProduct.comul_tmul, TensorProduct.comul_tmul]
    change TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℝ ℂ ℝ ℂ ℂ ℂ A₀ A₀
        (((1 : ℂ) ⊗ₜ[ℂ] conj z) ⊗ₜ[ℝ] Coalgebra.comul (R := ℝ) a) =
      TensorProduct.congr (complexEquiv A₀) (complexEquiv A₀)
        (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℝ ℂ ℝ ℂ ℂ ℂ A₀ A₀
          (((1 : ℂ) ⊗ₜ[ℂ] z) ⊗ₜ[ℝ] Coalgebra.comul (R := ℝ) a))
    generalize Coalgebra.comul (R := ℝ) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [TensorProduct.tmul_add, map_add, ht, hu]
    | tmul a b =>
      simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        TensorProduct.congr_tmul, complexEquiv_tmul, _root_.map_one]

/-- Scalar conjugation on the complexification of a real coordinate Hopf algebra. -/
def complexification : CoordinateConjugation A where
  equiv := complexEquiv A₀
  involutive := complexAlg_involutive A₀
  map_one := _root_.map_one cAlg
  map_mul := _root_.map_mul cAlg
  counit := complexEquiv_counit A₀
  comul := complexEquiv_comul A₀

@[simp] theorem complexification_tmul (z : ℂ) (a : A₀) :
    (complexification A₀).equiv (z ⊗ₜ[ℝ] a) = conj z ⊗ₜ[ℝ] a := rfl

end ClassicalFPP.CoordinateConjugation

