import AlgebraicFPP.SpectralPolynomialExchange
import AlgebraicFPP.SpectralExchangeTrace

/-! The two consecutive matrix entries as a bilinear form on polynomials. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

variable [Algebra ℝ R]

def principalTrace (E : Matrix I I R) (S : Finset I) (p : ℝ[X]) : R :=
  ∑ i ∈ S, aeval E p i i

/-- The first index lies in the source row. The second index lies
in the target row. Operators act from right to left. -/
def contraction (E : Matrix I I R) (S T : Finset I) (p q : ℝ[X]) : R :=
  ∑ i ∈ S, ∑ j ∈ T, aeval E p i j * aeval E q j i

def pairing (E : Matrix I I R) (S T : Finset I) (t : R →ₗ[ℝ] ℝ) :
    ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ t (contraction E S T p q)
      map_add' := by
        intro q q'
        simp only [contraction,map_add,Matrix.add_apply,mul_add,sum_add_distrib]
      map_smul' := by
        intro c q
        simp only [contraction,map_smul,Matrix.smul_apply,mul_smul_comm,← smul_sum,
          RingHom.id_apply] }
  map_add' p p' := by
    apply LinearMap.ext
    intro q
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,contraction,map_add,
      Matrix.add_apply,add_mul,sum_add_distrib]
  map_smul' c p := by
    apply LinearMap.ext
    intro q
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,contraction,map_smul,
      Matrix.smul_apply,smul_mul_assoc,← smul_sum,RingHom.id_apply]

theorem pairing_apply (E : Matrix I I R) (S T : Finset I) (t : R →ₗ[ℝ] ℝ) (p q : ℝ[X]) :
    pairing E S T t p q = t (contraction E S T p q) := rfl

theorem principalTrace_product (E : Matrix I I R) (S T : Finset I) (p q : ℝ[X]) :
    (∑ i ∈ S, ∑ j ∈ T, aeval E p j j * aeval E q i i) =
      principalTrace E T p * principalTrace E S q := by
  unfold principalTrace
  rw [mul_sum]
  simp only [sum_mul]

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
