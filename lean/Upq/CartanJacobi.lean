import Upq.CartanPull
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Jacobi's formula for a real path of invertible complex matrices -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ}
    {A : ℝ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}

private theorem off_identity {σ : Equiv.Perm ι} (hs : σ ≠ 1) (i : ι) :
    (∏ j ∈ univ.erase i, (1 : Matrix ι ι ℂ) (σ j) j) = 0 := by
  obtain ⟨k,hk,hne⟩ : ∃ k, k ≠ i ∧ σ k ≠ k := by
    by_contra! h
    apply hs
    ext x
    change σ x = x
    by_cases e : x = i
    · subst x
      by_contra hn
      exact hn (σ.injective (h _ hn))
    exact h _ e
  exact prod_eq_zero (mem_erase.mpr ⟨hk,mem_univ _⟩) (by simp [hne])

theorem det_at_one (h : ∀ i j, HasDerivAt (fun z ↦ A z i j) (B i j) t) (ht : A t = 1) :
    HasDerivAt (fun z ↦ (A z).det) B.trace t := by
  have hd (σ : Equiv.Perm ι) := HasDerivAt.fun_finsetProd (u := univ)
    (fun i _ ↦ h (σ i) i)
  have he := HasDerivAt.fun_sum (u := univ) (fun σ _ ↦
    (hd σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ))
  simp only [ht,← det_apply'] at he
  rw [sum_eq_single (1 : Equiv.Perm ι)] at he
  · simpa [Matrix.trace,Matrix.one_apply] using he
  · intro σ _ hs
    simp [off_identity hs]
  · simp

theorem det_derivative (h : ∀ i j, HasDerivAt (fun z ↦ A z i j) (B i j) t)
    (ht : IsUnit (A t)) :
    HasDerivAt (fun z ↦ (A z).det) ((A t).det * ((A t)⁻¹ * B).trace) t := by
  let U := (A t)⁻¹
  have hU : U * A t = 1 := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ht)
  have hd (i j : ι) :
      HasDerivAt (fun z ↦ (U * A z) i j) ((U * B) i j) t := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ ↦ (h k j).const_mul _
  have he := (det_at_one (A := fun z ↦ U * A z) (B := U * B) hd hU).const_mul (A t).det
  simpa only [← det_mul,← Matrix.mul_assoc,mul_eq_one_comm.mp hU,Matrix.one_mul] using he

theorem diff_det (h : ∀ i j, DifferentiableAt ℝ (fun z ↦ A z i j) t) :
    DifferentiableAt ℝ (fun z ↦ (A z).det) t := by
  simp_rw [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ ↦ (DifferentiableAt.fun_finsetProd (u := univ)
    (fun i _ ↦ h (σ i) i)).const_mul _

theorem diff_inv (h : ∀ i j, DifferentiableAt ℝ (fun z ↦ A z i j) t)
    (ht : IsUnit (A t)) (i j : ι) :
    DifferentiableAt ℝ (fun z ↦ (A z)⁻¹ i j) t := by
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  apply ((diff_det h).inv ((isUnit_iff_isUnit_det _).mp ht).ne_zero).mul
  apply diff_det (A := fun z ↦ (A z).updateRow j (Pi.single i 1))
  intro k l
  by_cases he : k = j
  · simp [he]
  · simpa [he] using h k l

end Upq.Cartan
end
