import Upq.VacuumDeterminant

/-! # Polynomial growth on the real group in Cartan coordinates -/

noncomputable section
open ClassicalFPP Matrix Finset Real
namespace Upq.Cartan
variable {p q : ℕ}
local notation "J" => unitarySignatureMatrix p q
local notation "Mat" => UnitaryMatrixLie p q

/-- One plus the squared Hilbert–Schmidt norm. -/
def height (g : RealGroup p q) := 1 + ‖trace (star (matrix g) * matrix g)‖

theorem height_rotation (k l : Rotation p q) (g : RealGroup p q) :
    height (k.val * g * l.val) = height g := by
  let K := matrix k.val
  let L := matrix l.val
  let X := matrix g
  have hk : star K * K = 1 := k.property
  have hl : L * star L = 1 := mul_eq_one_comm.mp l.property
  change 1 + ‖trace (star (K * X * L) * (K * X * L))‖ = _
  rw [star_mul,star_mul,mul_assoc,trace_mul_comm (star L),← mul_assoc,
    ← mul_assoc,mul_assoc (star X) (star K),hk,mul_one]
  simp only [mul_assoc,hl,mul_one]
  rfl

theorem radius_nonneg {d : ℕ} (t : Cartan d) : 0 ≤ radius t :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem boost_bound (t : Cartan (min p q)) (i j : Index p q) :
    ‖boost p q t i j‖ ≤ exp (radius t) := by
  have ha (i : ℕ) : |direction p q t i| ≤ radius t := by
    rw [direction]
    split
    · exact single_le_sum (f := fun j ↦ |t j|) (fun _ _ ↦ abs_nonneg _) (mem_univ _)
    rw [abs_zero]; exact radius_nonneg t
  have hc (i : ℕ) : |cosh (direction p q t i)| ≤ exp (radius t) := by
    rw [abs_of_pos (cosh_pos _)]
    refine (show ∀ x : ℝ, cosh x ≤ exp |x| from fun x ↦ ?_) _ |>.trans (exp_le_exp.mpr (ha i))
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (le_abs_self x),exp_le_exp.mpr (neg_le_abs x)]
  have hs (i : ℕ) := (sinh_bound _).trans (exp_le_exp.mpr (ha i))
  cases i <;> cases j <;> simp only [boost] <;> split <;>
    simp only [Complex.norm_real,norm_eq_abs,norm_zero] <;>
    first | exact hc _ | exact hs _ | exact (exp_pos _).le

def heightConstant (p q : ℕ) : ℝ := 1 + (p+q:ℕ)^2

theorem height_bound (P : Polar p q) (k l : Rotation p q) (t : Cartan (min p q)) :
    height (k.val * P.a t * l.val) ≤ heightConstant p q * exp (2*radius t) := by
  let X := matrix (P.a t)
  have hb (i j : Fin (p+q)) : ‖X i j‖ ≤ exp (radius t) := by
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Index p q ≃ _).surjective i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Index p q ≃ _).surjective j
    rw [show X = matrix (P.a t) by rfl,P.entry]
    exact boost_bound _ _ _
  have ht : ‖trace (star X * X)‖ ≤ ∑ _ : Fin (p+q), ∑ _ : Fin (p+q), exp (2*radius t) := by
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [Matrix.diag_apply,Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [star_eq_conjTranspose,conjTranspose_apply,norm_mul,norm_star,two_mul,exp_add]
    exact mul_self_le_mul_self (norm_nonneg _) (hb _ _)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [height_rotation,height,heightConstant]
  exact (add_le_add (one_le_exp_iff.mpr (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (radius_nonneg t))) ht).trans_eq
    (by ring)

end Upq.Cartan
end
