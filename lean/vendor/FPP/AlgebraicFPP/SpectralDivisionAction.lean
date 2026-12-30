import AlgebraicFPP.SpectralDivision

/-! Evaluation of the divided difference on an endomorphism. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem divided_apply (M : Module.End ℝ E) (p : ℝ[X]) (s : ℝ) (v : E) :
    s • (aeval M (divided s p) v) - M (aeval M (divided s p) v) =
      (p.eval s) • v - (aeval M p) v := by
  have e := DFunLike.congr_fun (congrArg (aeval M) (factor s p)) v
  rw [map_mul,map_sub,aeval_X,aeval_C,Module.End.mul_apply,
    LinearMap.sub_apply,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
    Module.End.one_apply,map_sub,aeval_C,LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply] at e
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg e).trans (neg_sub _ _))

def coefficient (M : Module.End ℝ E) (u : E) (ℓ : E →ₗ[ℝ] ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ℓ (aeval M p u)
  map_add' p q := by rw [map_add,LinearMap.add_apply,map_add]
  map_smul' c p := by rw [map_smul,LinearMap.smul_apply,map_smul]; rfl

theorem continuous_cancel {ι : Type} (s : Finset ι) (x : ι → ℝ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ u, (∏ i ∈ s, (u-x i)) * f u = (∏ i ∈ s, (u-x i)) * g u) :
    f = g := by
  induction s using Finset.induction_on with
  | empty => ext u; simpa using he u
  | @insert i t hi ih =>
    apply ih
    have e : (fun u ↦ (∏ j ∈ t, (u-x j)) * f u) =
        (fun u ↦ (∏ j ∈ t, (u-x j)) * g u) := by
      refine Continuous.ext_on (dense_compl_singleton (x i)) (by fun_prop) (by fun_prop) ?_
      intro u hu
      have h : u - x i ≠ 0 := sub_ne_zero.mpr hu
      have h' := he u
      simp only [prod_insert hi,mul_assoc] at h'
      exact mul_left_cancel₀ h h'
    exact congrFun e

end SpectralPolynomial

end ClassicalFPP
