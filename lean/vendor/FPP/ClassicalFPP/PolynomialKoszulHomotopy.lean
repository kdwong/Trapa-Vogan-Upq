import ClassicalFPP.KoszulExteriorOperators
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct
open MvPolynomial

variable {I W : Type*} [Fintype I] [DecidableEq I] [AddCommGroup W] [Module ℂ W]

local notation "Pol" => MvPolynomial I ℂ

/-- The Koszul differential for the coordinate variables of a polynomial algebra. -/
def polynomialKoszulBoundary (b : Module.Basis I ℂ W) (n : ℕ) : Chains W Pol (n + 1) →ₗ[ℂ] Chains W Pol n :=
  ∑ i, TensorProduct.map (exteriorContraction (b.coord i) n) (LinearMap.mulLeft ℂ (X i : Pol))

/-- The homotopy obtained by applying each partial derivative and inserting the corresponding vector. -/
def polynomialKoszulHomotopy (b : Module.Basis I ℂ W) (n : ℕ) : Chains W Pol n →ₗ[ℂ] Chains W Pol (n + 1) :=
  ∑ i, TensorProduct.map (exteriorInsertion (b i) n) (pderiv i).toLinearMap

omit [DecidableEq I] in
theorem polynomialKoszulBoundary_tmul (b : Module.Basis I ℂ W) (n : ℕ) (z : ⋀[ℂ]^(n + 1) W) (p : Pol) :
    polynomialKoszulBoundary b n (z ⊗ₜ[ℂ] p) =
      ∑ i, exteriorContraction (b.coord i) n z ⊗ₜ[ℂ] (X i * p) := by
  simp only [polynomialKoszulBoundary, LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.mulLeft_apply]

omit [DecidableEq I] in
theorem polynomialKoszulHomotopy_tmul (b : Module.Basis I ℂ W) (n : ℕ) (z : ⋀[ℂ]^n W) (p : Pol) :
    polynomialKoszulHomotopy b n (z ⊗ₜ[ℂ] p) =
      ∑ i, exteriorInsertion (b i) n z ⊗ₜ[ℂ] pderiv i p := by
  simp only [polynomialKoszulHomotopy, LinearMap.sum_apply, TensorProduct.map_tmul]
  rfl

omit [Fintype I] in
private theorem polynomialKoszul_pair (b : Module.Basis I ℂ W) (n : ℕ) (z : ⋀[ℂ]^(n + 1) W)
    (p : Pol) (i j : I) :
    exteriorContraction (b.coord i) (n + 1) (exteriorInsertion (b j) (n + 1) z) ⊗ₜ[ℂ] (X i * pderiv j p) +
      exteriorInsertion (b j) n (exteriorContraction (b.coord i) n z) ⊗ₜ[ℂ] pderiv j (X i * p) =
    if i = j then
      z ⊗ₜ[ℂ] (X j * pderiv j p) + exteriorInsertion (b j) n (exteriorContraction (b.coord j) n z) ⊗ₜ[ℂ] p
    else 0 := by
  by_cases h : i = j
  · subst j
    simp only [exteriorContraction_insertion, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, one_smul, pderiv_mul, pderiv_X_self, one_mul,
      TensorProduct.sub_tmul, TensorProduct.tmul_add]
    abel
  · simp only [if_neg h, exteriorContraction_insertion, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne h, zero_smul, zero_sub, pderiv_mul, pderiv_X_of_ne h, zero_mul, zero_add,
      TensorProduct.neg_tmul]
    abel

/-- In positive exterior degree the Koszul homotopy counts total polynomial and exterior degree. -/
theorem polynomialKoszul_homotopy_tmul (b : Module.Basis I ℂ W) (n : ℕ) (z : ⋀[ℂ]^(n + 1) W)
    (p : Pol) {r : ℕ} (hp : p.IsHomogeneous r) :
    polynomialKoszulBoundary b (n + 1) (polynomialKoszulHomotopy b (n + 1) (z ⊗ₜ[ℂ] p)) +
      polynomialKoszulHomotopy b n (polynomialKoszulBoundary b n (z ⊗ₜ[ℂ] p)) =
        ((r + (n + 1) : ℕ) : ℂ) • (z ⊗ₜ[ℂ] p) := by
  have h₁ :
      polynomialKoszulBoundary b (n + 1) (polynomialKoszulHomotopy b (n + 1) (z ⊗ₜ[ℂ] p)) =
        ∑ j, ∑ i, exteriorContraction (b.coord i) (n + 1) (exteriorInsertion (b j) (n + 1) z) ⊗ₜ[ℂ]
          (X i * pderiv j p) := by
    simp only [polynomialKoszulHomotopy_tmul, map_sum, polynomialKoszulBoundary_tmul]
  have h₂ :
      polynomialKoszulHomotopy b n (polynomialKoszulBoundary b n (z ⊗ₜ[ℂ] p)) =
        ∑ j, ∑ i, exteriorInsertion (b j) n (exteriorContraction (b.coord i) n z) ⊗ₜ[ℂ]
          pderiv j (X i * p) := by
    simp only [polynomialKoszulBoundary_tmul, map_sum, polynomialKoszulHomotopy_tmul]
    exact Finset.sum_comm
  rw [h₁, h₂, ← Finset.sum_add_distrib]
  calc
    _ = ∑ j, (z ⊗ₜ[ℂ] (X j * pderiv j p) +
          exteriorInsertion (b j) n (exteriorContraction (b.coord j) n z) ⊗ₜ[ℂ] p) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_add_distrib]
      simp only [polynomialKoszul_pair b n z p, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul,
        hp.sum_X_mul_pderiv, sum_exteriorInsertion_contraction]
      rw [← Nat.cast_smul_eq_nsmul ℂ, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        ← add_smul]
      simp only [Nat.cast_add]


omit [DecidableEq I] in
/-- The polynomial Koszul boundary on the standard exterior and monomial generators. -/
theorem polynomialKoszulBoundary_monomial (b : Module.Basis I ℂ W) (n : ℕ)
    (v : Fin (n + 1) → I) (α : I →₀ ℕ) :
    polynomialKoszulBoundary b n (exteriorPower.ιMulti ℂ (n + 1) (b ∘ v) ⊗ₜ[ℂ] monomial α 1) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        (exteriorPower.ιMulti ℂ n (j.removeNth (b ∘ v)) ⊗ₜ[ℂ] monomial (α + Finsupp.single (v j) 1) 1) := by
  classical
  rw [polynomialKoszulBoundary_tmul]
  simp only [exteriorContraction_apply, TensorProduct.sum_tmul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (v j)]
  · simp only [Function.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
    rw [← TensorProduct.smul_tmul', X, monomial_mul, one_mul, add_comm (Finsupp.single (v j) 1) α]
  · intro i _ hi
    simp only [Function.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hi,
      zero_smul, smul_zero, TensorProduct.zero_tmul]
  · simp

end ClassicalFPP.LieCochain
