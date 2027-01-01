import Upq.GridWeights

/-! # Restriction of polynomials to coordinate subspaces -/

noncomputable section
open MvPolynomial Finset
namespace Upq.Oscillator.Grid

variable {σ α β : Type}
open Classical


/-- Set all variables with indices in the range of u equal to zero. -/
def restrictZero (u : α → σ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun i ↦ if i ∈ Set.range u then 0 else X i

theorem restrictZero_X {u : α → σ} {i : σ} (h : i ∉ Set.range u) :
    restrictZero u (X i) = X i := by rw [restrictZero,aeval_X,if_neg h]

theorem restrictZero_monomial (u : α → σ) (m : σ →₀ ℕ) (z : ℂ) :
    restrictZero u (monomial m z) =
      if ∀ a, m (u a) = 0 then monomial m z else 0 := by
  rw [restrictZero,aeval_monomial]
  unfold Finsupp.prod
  split
  next h =>
    have he : (∏ i ∈ m.support, (if i ∈ Set.range u then (0 : MvPolynomial σ ℂ) else X i) ^ m i)
        = ∏ i ∈ m.support, (X i : MvPolynomial σ ℂ) ^ m i := by
      apply prod_congr rfl
      intro i hi
      rw [if_neg]
      rintro ⟨a,rfl⟩
      exact (Finsupp.mem_support_iff.mp hi) (h a)
    rw [he,prod_X_pow_eq_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      smul_monomial,smul_eq_mul,mul_one]
  next h =>
    push Not at h
    obtain ⟨a,ha⟩ := h
    rw [prod_eq_zero (Finsupp.mem_support_iff.mpr ha)
      (by simp only [if_pos (show u a ∈ Set.range u from ⟨a,rfl⟩),zero_pow ha]),mul_zero]

theorem restrictZero_coeff (u : α → σ) (f : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    coeff m (restrictZero u f) = if ∀ a, m (u a) = 0 then coeff m f else 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial n z =>
    rw [restrictZero_monomial]
    by_cases hn : n = m
    · subst n
      split <;> simp
    · split_ifs <;> simp [coeff_monomial,hn]
  | add f g hf hg =>
    rw [map_add,coeff_add,hf,hg,coeff_add]
    split <;> simp

theorem restricted_zero {u : α → σ} {f : MvPolynomial σ ℂ} :
    restrictZero u f = 0 ↔ ∀ m ∈ f.support, ∃ a, m (u a) ≠ 0 := by
  constructor
  · intro h m hm
    by_contra! he
    apply mem_support_iff.mp hm
    simpa only [h,coeff_zero,if_pos he] using (restrictZero_coeff u f m).symm
  · intro h
    ext m
    rw [restrictZero_coeff,coeff_zero]
    split
    · next he =>
        by_contra hn
        obtain ⟨a,ha⟩ := h m (mem_support_iff.mpr hn)
        exact ha (he a)
    · rfl

theorem restrictZero_pderiv {u : α → σ} {i : σ} (h : i ∉ Set.range u) (f : MvPolynomial σ ℂ) :
    restrictZero u (pderiv i f) = pderiv i (restrictZero u f) := by
  ext m
  rw [restrictZero_coeff,coeff_pderiv,coeff_pderiv,restrictZero_coeff]
  have he (a : α) : u a ≠ i := fun ha ↦ h ⟨a,ha⟩
  simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne (he _),add_zero]
  split <;> simp

theorem commute (f : MvPolynomial σ ℂ) (i j : σ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  by_cases h : i = j
  · rw [h]
  ext m
  simp only [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne (Ne.symm h),add_zero,add_right_comm m]
  ring

end Upq.Oscillator.Grid
end
