import AlgebraicFPP.SpectralBlockRecurrence
import AlgebraicFPP.SpectralReductionProducts

/-! Restriction of every matrix polynomial to the initial piece for a cut. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℝ Y]
local notation "EndY" => Module.End ℝ Y
local notation "Mat" => Matrix I I (Module.End ℝ Y)

namespace Cut

variable {J : Cut I} {E : Matrix I I (Module.End ℝ Y)} {t : ℝ[X] →ₗ[ℝ] ℝ} {v : Y}

theorem Initial.compress (h : J.Initial E t v) (he : Covariant E E)
    (p : ℝ[X]) (i j : ↥J.axes) :
    aeval E p i.val j.val v = aeval (J.matrix E) (reduceBy t p) i j v := by
  induction p using Polynomial.induction_on' generalizing i with
  | add p q hp hq =>
    simp only [map_add,Matrix.add_apply,LinearMap.add_apply,hp,hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n generalizing i with
    | zero =>
      rw [pow_zero,mul_one,reduceBy_C,aeval_C,aeval_C]
      simp only [Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,Matrix.one_apply,
        LinearMap.smul_apply,Subtype.val_inj]
    | succ n ih =>
      let p : ℝ[X] := C c * X^n
      rw [pow_succ',mul_left_comm (C c)]
      change aeval E (X * p) i.val j.val v =
        aeval (J.matrix E) (reduceBy t (X * p)) i j v
      rw [h.recurrence he p i.property j.property,reduceBy_X_mul,map_sub,
        map_mul (aeval (J.matrix E)) X (reduceBy t p),aeval_X,aeval_C,
        Algebra.algebraMap_eq_smul_one,
        Matrix.sub_apply,LinearMap.sub_apply,Matrix.smul_apply,LinearMap.smul_apply]
      have em : J.matrix E * aeval (J.matrix E) (reduceBy t p) =
          E.submatrix (@Subtype.val I (· ∈ J.axes)) (@Subtype.val I (· ∈ J.axes)) *
            aeval (J.matrix E) (reduceBy t p) + (J.high.card : ℝ) •
            aeval (J.matrix E) (reduceBy t p) := by
        rw [Cut.matrix,add_mul,smul_mul_assoc,one_mul]
      rw [em,Matrix.add_apply,LinearMap.add_apply,Matrix.smul_apply,LinearMap.smul_apply,
        Matrix.mul_apply,LinearMap.sum_apply,
        ← sum_attach J.axes (fun k ↦ E i.val k (aeval E p k j.val v))]
      have h₁ : ∀ k : ↥J.axes, aeval E p k.val j.val v =
          aeval (J.matrix E) (reduceBy t p) k j v := ih
      simp only [h₁,Matrix.submatrix_apply,Module.End.mul_apply,Matrix.one_apply,Subtype.val_inj,
        Finset.attach_eq_univ]
      split_ifs <;> simp [add_sub_assoc]

theorem Initial.compress_product (h : J.Initial E t v) (he : Covariant E E)
    (p q : ℝ[X]) (i j k l : ↥J.axes) :
    aeval E p i.val j.val (aeval E q k.val l.val v) =
      aeval (J.matrix E) (reduceBy t p) i j (aeval (J.matrix E) (reduceBy t q) k l v) := by
  rw [h.compress he q k l,(h.polynomial he _ k l).compress he p i j]

end Cut

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
