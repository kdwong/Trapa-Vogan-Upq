import Upq.CartanBlocks

/-! # The absolute value of the one-column vacuum coefficient -/

noncomputable section
open ClassicalFPP Matrix Finset Real
namespace Upq.Cartan
variable {p q : ℕ}

private theorem cosh_product (t : Cartan (min p q)) (n : ℕ) (h : min p q ≤ n) :
    (∏ i : Fin n, cosh (direction p q t i.val)) = (amplitude t)⁻¹ := by
  let f := fun i ↦ cosh (direction p q t i)
  rw [Fin.prod_univ_eq_prod_range f,← prod_range_mul_prod_Ico f h]
  have he : (∏ i ∈ Ico (min p q) n, f i) = 1 := prod_eq_one fun i hi ↦ by
    rw [show f i = cosh (direction p q t i) by rfl,direction,dif_neg
      (not_lt.mpr (mem_Ico.mp hi).1),cosh_zero]
  rw [he,mul_one,← Fin.prod_univ_eq_prod_range,amplitude,prod_inv_distrib,inv_inv]
  exact prod_congr rfl fun i _ ↦ by simp only [f,direction,dif_pos i.isLt,Fin.eta]

theorem modulus_cartan (P : Polar p q) (t : Cartan (min p q)) :
    modulus (P.a t) = ((amplitude t)^2)⁻¹ := by
  rw [modulus,blocks_boost,det_diagonal,norm_prod]
  let f (i : Index p q) := cosh (direction p q t (Sum.elim Fin.val Fin.val i))
  have hf : (∏ i, f i) = ∏ i, ‖shift p q t i‖ := by
    refine Fintype.prod_equiv finSumFinEquiv _ _ fun i ↦ ?_
    simp only [f,shift,Equiv.symm_apply_apply,Complex.norm_real,norm_eq_abs,
      abs_of_pos (cosh_pos _)]
  rw [← hf,Fintype.prod_sum_type]
  exact (congrArg₂ (· * ·) (cosh_product t p (min_le_left p q))
    (cosh_product t q (min_le_right p q))).trans (by rw [sq,mul_inv])

/-- In the determinant formula for the oscillator coefficient,
the two complex blocks contribute one factor each in absolute value. -/
def vacuumNorm (g : RealGroup p q) : ℝ := √((modulus g)⁻¹)

theorem vacuum_cartan (P : Polar p q) (t : Cartan (min p q)) :
    vacuumNorm (P.a t) = amplitude t := by
  rw [vacuumNorm,modulus_cartan,inv_inv,Real.sqrt_sq (amplitude_pos _).le]

theorem vacuum_angular (P : Polar p q) (k l : Rotation p q) (t : Cartan (min p q)) :
    vacuumNorm (k.val * P.a t * l.val) = amplitude t := by
  rw [vacuumNorm,modulus_rotation,← vacuum_cartan P]
  rfl

end Upq.Cartan
end
