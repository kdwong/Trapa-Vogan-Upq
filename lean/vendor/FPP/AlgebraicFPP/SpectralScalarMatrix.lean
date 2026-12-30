import AlgebraicFPP.SpectralBlockCompression
import AlgebraicFPP.SpectralTranslation

/-! Scalar translates and principal submatrices of the matrix of generators. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

variable {E : Matrix I I R}

theorem Covariant.submatrix (h : Covariant E E) {J : Type} [DecidableEq J]
    (f : J → I) (hf : Function.Injective f) :
    Covariant (E.submatrix f f) (E.submatrix f f) := by
  intro i j k l
  simpa only [Matrix.submatrix_apply,hf.eq_iff] using h (f i) (f j) (f k) (f l)

variable [Algebra ℝ R]

theorem Covariant.shift {P : Matrix I I R} (h : Covariant E P) (c : ℝ) :
    Covariant (E + c • 1) P := by
  intro i j k l
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,← h i j k l]
  have e (r s : R) : comm (r + c • 1) s = comm r s := by
    simp only [comm,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    abel
  split_ifs <;> simp [e]

theorem Covariant.translate (h : Covariant E E) (c : ℝ) :
    Covariant (E + c • 1) (E + c • 1) := by
  have h' := scalar_covariant E c
  rw [Algebra.algebraMap_eq_smul_one] at h'
  exact (h.add h').shift c

theorem aeval_shift (E : Matrix I I R) (c : ℝ) (p : ℝ[X]) :
    aeval (E + c • 1) p = aeval E (taylor c p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,taylor_mul,taylor_C,taylor_X_pow]
    simp only [map_mul,map_pow,map_add,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one]

theorem Covariant.cut {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {F : Matrix I I (Module.End ℝ Y)} (h : Covariant F F) (J : Cut I) :
    Covariant (J.matrix F) (J.matrix F) :=
  (h.submatrix (fun i : ↥J.axes ↦ i.val) Subtype.val_injective).translate _


end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
