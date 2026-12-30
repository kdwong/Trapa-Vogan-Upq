import ClassicalFPP.PolynomialKoszulHomotopy
import ClassicalFPP.FinsuppFilteredGraded
import Mathlib.LinearAlgebra.DirectSum.Finsupp

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct
open MvPolynomial

variable {I W : Type*} [Fintype I] [DecidableEq I] [AddCommGroup W] [Module ℂ W]

local notation "Pol" => MvPolynomial I ℂ
local instance polynomialKoszulChainsAddGroup (n : ℕ) : AddCommGroup (Chains W Pol n) := TensorProduct.addCommGroup

/-- Expand a polynomial exterior chain in its polynomial monomials. -/
def polynomialPBWCoordinates (n : ℕ) : Chains W Pol n ≃ₗ[ℂ] ((I →₀ ℕ) →₀ ⋀[ℂ]^n W) :=
  ((AddMonoidAlgebra.coeffLinearEquiv ℂ : Pol ≃ₗ[ℂ] (I →₀ ℕ) →₀ ℂ).lTensor (⋀[ℂ]^n W)).trans
    (TensorProduct.finsuppScalarRight ℂ ℂ (⋀[ℂ]^n W) (I →₀ ℕ))

omit [Fintype I] in
@[simp] theorem polynomialPBWCoordinates_monomial (n : ℕ) (w : ⋀[ℂ]^n W) (a : I →₀ ℕ) (c : ℂ) :
    polynomialPBWCoordinates n (w ⊗ₜ[ℂ] monomial a c) = Finsupp.single a (c • w) := by
  apply Finsupp.ext
  intro j
  rw [polynomialPBWCoordinates, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
    TensorProduct.finsuppScalarRight_apply_tmul_apply, Finsupp.single_apply]
  change (monomial a c).coeff j • w = _
  rw [coeff_monomial]
  by_cases hj : a = j <;> simp [hj]

private abbrev polynomialTotalDegree (n : ℕ) (a : I →₀ ℕ) : ℕ := a.degree + n

/-- The polynomial Koszul chains of fixed total degree. -/
def polynomialKoszulDegree (n r : ℕ) : Submodule ℂ (Chains W Pol n) :=
  (finsuppDegreePiece (V := ⋀[ℂ]^n W) (k := ℂ) (polynomialTotalDegree (I := I) n) r).comap
    (polynomialPBWCoordinates n).toLinearMap

omit [Fintype I] in
theorem polynomialKoszul_monomial_mem (n r : ℕ) (w : ⋀[ℂ]^n W) (a : I →₀ ℕ) (c : ℂ)
    (h : a.degree + n = r) : w ⊗ₜ[ℂ] monomial a c ∈ polynomialKoszulDegree n r := by
  change polynomialPBWCoordinates n (w ⊗ₜ[ℂ] monomial a c) ∈ finsuppDegreePiece (k := ℂ) _ r
  rw [polynomialPBWCoordinates_monomial]
  exact Finsupp.single_mem_supported ℂ _ h

omit [Fintype I] in
theorem polynomialKoszulDegree_le (n r : ℕ) (S : Submodule ℂ (Chains W Pol n))
    (hgen : ∀ (a : I →₀ ℕ) (w : ⋀[ℂ]^n W), a.degree + n = r → w ⊗ₜ[ℂ] monomial a 1 ∈ S) :
    polynomialKoszulDegree n r ≤ S := by
  intro z hz
  let E := polynomialPBWCoordinates (I := I) (W := W) n
  let f := E z
  have hf : f ∈ finsuppDegreePiece (k := ℂ) (polynomialTotalDegree n) r := hz
  have hsum : (∑ a ∈ f.support, f a ⊗ₜ[ℂ] monomial a 1) = z := by
    apply E.injective
    simp only [map_sum, E, polynomialPBWCoordinates_monomial, one_smul]
    exact Finsupp.sum_single f
  rw [← hsum]
  exact S.sum_mem fun a ha ↦ hgen a (f a) ((Finsupp.mem_supported ℂ f).mp hf ha)

/-- The Koszul boundary preserves total degree. -/
theorem polynomialKoszulBoundary_degree (b : Module.Basis I ℂ W) (n r : ℕ) :
    polynomialKoszulDegree (I := I) (W := W) (n + 1) r ≤
      (polynomialKoszulDegree n r).comap (polynomialKoszulBoundary b n) := by
  apply polynomialKoszulDegree_le
  intro a w ha
  change polynomialKoszulBoundary b n (w ⊗ₜ[ℂ] monomial a 1) ∈ polynomialKoszulDegree n r
  rw [polynomialKoszulBoundary_tmul]
  apply Submodule.sum_mem
  intro i _
  rw [X, monomial_mul, mul_one]
  apply polynomialKoszul_monomial_mem
  rw [map_add, Finsupp.degree_single]
  omega

/-- Inserting an exterior vector and differentiating its polynomial variable preserves total degree. -/
theorem polynomialKoszulHomotopy_degree (b : Module.Basis I ℂ W) (n r : ℕ) :
    polynomialKoszulDegree (I := I) (W := W) n r ≤
      (polynomialKoszulDegree (n + 1) r).comap (polynomialKoszulHomotopy b n) := by
  apply polynomialKoszulDegree_le
  intro a w ha
  change polynomialKoszulHomotopy b n (w ⊗ₜ[ℂ] monomial a 1) ∈ polynomialKoszulDegree (n + 1) r
  rw [polynomialKoszulHomotopy_tmul]
  apply Submodule.sum_mem
  intro i _
  rw [pderiv_monomial]
  by_cases hi : a i = 0
  · simp only [hi, Nat.cast_zero, mul_zero, map_zero, TensorProduct.tmul_zero]
    exact Submodule.zero_mem _
  · apply polynomialKoszul_monomial_mem
    have he : a - Finsupp.single i 1 + Finsupp.single i 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
    have hdeg := congrArg (fun x : I →₀ ℕ ↦ x.degree) he
    rw [map_add, Finsupp.degree_single] at hdeg
    omega

theorem polynomialKoszul_homotopy_degree (b : Module.Basis I ℂ W) (n r : ℕ) (z : Chains W Pol (n + 1))
    (hz : z ∈ polynomialKoszulDegree (n + 1) r) :
    polynomialKoszulBoundary b (n + 1) (polynomialKoszulHomotopy b (n + 1) z) +
      polynomialKoszulHomotopy b n (polynomialKoszulBoundary b n z) = (r : ℂ) • z := by
  let T : Chains W Pol (n + 1) →ₗ[ℂ] Chains W Pol (n + 1) := (polynomialKoszulBoundary b (n + 1)).comp (polynomialKoszulHomotopy b (n + 1)) +
    (polynomialKoszulHomotopy b n).comp (polynomialKoszulBoundary b n)
  have hk : polynomialKoszulDegree (I := I) (W := W) (n + 1) r ≤
      LinearMap.ker (T - (r : ℂ) • (LinearMap.id : Chains W Pol (n + 1) →ₗ[ℂ] Chains W Pol (n + 1))) := by
    apply polynomialKoszulDegree_le
    intro a w ha
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    exact (polynomialKoszul_homotopy_tmul b n w (monomial a 1)
      (isHomogeneous_monomial 1 rfl)).trans (by rw [ha])
  have h := LinearMap.mem_ker.mp (hk hz)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h
  exact h

/-- Every homogeneous polynomial Koszul cycle of positive exterior and total degrees is a boundary
of the same total degree. -/
theorem polynomialKoszul_cycle_preimage (b : Module.Basis I ℂ W) (n r : ℕ) (hr : 0 < r)
    (z : Chains W Pol (n + 1)) (hz : z ∈ polynomialKoszulDegree (n + 1) r)
    (hcycle : polynomialKoszulBoundary b n z = 0) :
    ∃ y ∈ polynomialKoszulDegree (n + 2) r, polynomialKoszulBoundary b (n + 1) y = z := by
  let h := polynomialKoszulHomotopy b (n + 1)
  let g := polynomialKoszulHomotopy b n
  let d := polynomialKoszulBoundary b (n + 1)
  let c : ℂ := (r : ℂ)⁻¹
  have hc : g (polynomialKoszulBoundary b n z) = 0 := (congrArg g hcycle).trans g.map_zero
  have he : d (h z) = (r : ℂ) • z :=
    (add_zero (d (h z))).symm.trans ((congrArg (d (h z) + ·) hc).symm.trans
      (polynomialKoszul_homotopy_degree b n r z hz))
  have hh : h z ∈ polynomialKoszulDegree (I := I) (W := W) (n + 2) r :=
    let hm := polynomialKoszulHomotopy_degree b (n + 1) r
    @hm z hz
  refine ⟨c • h z, (polynomialKoszulDegree (n + 2) r).smul_mem c hh, ?_⟩
  have hr₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
  have hmul : c * (r : ℂ) = 1 := inv_mul_cancel₀ hr₀
  calc
    d (c • h z) = c • d (h z) := d.map_smul c (h z)
    _ = c • ((r : ℂ) • z) := congrArg (fun w : Chains W Pol (n + 1) ↦ c • w) he
    _ = (c * (r : ℂ)) • z := (mul_smul c (r : ℂ) z).symm
    _ = 1 • z := congrArg (fun t : ℂ ↦ t • z) hmul
    _ = z := one_smul ℂ z

end ClassicalFPP.LieCochain
