import ClassicalFPP.SectionFourMatrixPermutationCenter
import Upq.Aq.NormalizedCenter

/-! # Central action on a triangular coefficient -/

noncomputable section
section
open ClassicalFPP ClassicalFPP.ParabolicPBW
open scoped Classical
namespace Upq.Aq.Central
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
open ClassicalFPP.SectionFour
variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
open Langlands.RealCoveringGroups
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

private theorem diagonal_decompose (H : matrixDiagonalLie n) :
    H.val = ∑ i, H.val i i • Matrix.single i i (1 : ℂ) := by
  simp only [Matrix.smul_single,smul_eq_mul,mul_one,Matrix.sum_single_eq_diagonal]
  exact (Matrix.IsDiag.diagonal_diag H.property).symm

/-- A functional with the indicated diagonal eigenvalues which kills
the strictly lower operators evaluates the entire enveloping centre. -/
theorem triangular_coefficient {V : Type} [AddCommGroup V] [Module ℂ V]
    (d : M →ₗ⁅ℂ⁆ Module.End ℂ V) (F : V →ₗ[ℂ] ℂ) (η : Fin n → ℂ)
    (hl : ∀ i j : Fin n, j < i → ∀ v, F (d (Matrix.single i j (1 : ℂ)) v) = 0)
    (hd : ∀ i : Fin n, ∀ v, F (d (Matrix.single i i (1 : ℂ)) v) = η i * F v)
    (z : Subalgebra.center ℂ (U M)) (v : V) :
    F (lift d z.val v) = ((matrixCartanEvaluation n η).comp (lowerCartanProjection n)) z * F v := by
  have hl' (x : matrixLowerStrictLie n) (v : V) : F (d x.val v) = 0 := by
    let B := matrixLowerBasis n
    rw [← B.sum_repr x]
    change F (d ((matrixLowerStrictLie n).incl.toLinearMap (∑ i, B.repr x i • B i)) v) = _
    rw [map_sum,map_sum,LinearMap.sum_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,map_smul,LinearMap.smul_apply,map_smul]
    change _ • F (d (matrixLowerBasis n i).val v) = _
    rw [matrixLowerBasis_single,hl _ _ i.property,smul_zero]
  have hd' (x : matrixDiagonalLie n) (v : V) :
      F (d x.val v) = matrixCartanLieCharacter n (η) x • F v := by
    change F (d x.val v) = (∑ i, η i * x.val i i) * F v
    conv in d x.val => rw [diagonal_decompose]
    rw [map_sum,LinearMap.sum_apply,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
    change _ * F (d (Matrix.single i i (1 : ℂ)) v) = _
    rw [hd,mul_left_comm,mul_assoc]
  have he := enveloping_evaluation_of_positive_congruence
    (matrixDiagonalLie n) (matrixLowerStrictLie n) d F (matrixCartanLieCharacter n (η))
    hl' hd' z.val (lowerCartanProjection n z) (lowerCartanProjection_spec n z) v
  exact he


end Upq.Aq.Central
end
end
