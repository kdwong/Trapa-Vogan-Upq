import AlgebraicFPP.SpectralContractionSimilarity

/-! Change of coefficient algebra for the polynomial contractions. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]
variable {J : Type} [Fintype J] [DecidableEq J]
  {A : Matrix J I R} {B : Matrix I J R}

variable {R' : Type} [Ring R'] [Algebra ℝ R] [Algebra ℝ R']

theorem aeval_map (g : R →ₐ[ℝ] R') (M : Matrix I I R) (p : ℝ[X]) :
    aeval (M.map g) p = (aeval M p).map g := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq]
    ext i j
    simp only [Matrix.add_apply,Matrix.map_apply,map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      rw [pow_zero,mul_one,aeval_C,aeval_C]
      ext i j
      simp only [Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,Matrix.map_apply,
        Matrix.one_apply,map_smul]
      split <;> simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc,map_mul (aeval (M.map g)) _ X,map_mul (aeval M) _ X,
        aeval_X,aeval_X,ih,Matrix.map_mul]

theorem contraction_map (g : R →ₐ[ℝ] R') (M : Matrix I I R) (S T : Finset I) (p q : ℝ[X]) :
    contraction (M.map g) S T p q = g (contraction M S T p q) := by
  simp only [contraction,aeval_map,Matrix.map_apply,map_sum,map_mul]

theorem Covariant.map {E P : Matrix I I R} (h : Covariant E P) (g : R →ₐ[ℝ] R') :
    Covariant (E.map g) (P.map g) := by
  intro i j k l
  have e := congrArg g (h i j k l)
  simp only [comm,map_sub,map_mul] at e
  simp only [Matrix.map_apply,comm]
  split_ifs at e ⊢ <;> simpa using e

theorem Respects.map {A : Matrix J I ℂ} {S : Finset I} {T : Finset J}
    (h : Respects A S T) [Algebra ℂ R] :
    Respects (A.map (algebraMap ℂ R)) S T := by
  intro i j he
  exact h i j fun e ↦ he (by rw [Matrix.map_apply,e,map_zero])

theorem complex_similarity [Algebra ℂ R] {A : Matrix J I ℂ} {B : Matrix I J ℂ}
    {S T : Finset I} {S' T' : Finset J} (hab : A*B = 1) (hba : B*A = 1)
    (hs : Respects A S S') (ht : Respects A T T') (E : Matrix I I R) (p q : ℝ[X]) :
    contraction (A.map (algebraMap ℂ R) * E * B.map (algebraMap ℂ R)) S' T' p q =
      contraction E S T p q := by
  refine contraction_similarity ?_ ?_ ?_ hs.map ht.map E p q
  · rw [← Matrix.map_mul,hab,Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul,hba,Matrix.map_one _ (map_zero _) (map_one _)]
  exact fun j i r ↦ Algebra.commutes _ _

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
