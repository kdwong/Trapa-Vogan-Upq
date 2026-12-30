import AlgebraicFPP.BalancedCoupled

/-! Annihilation of a triangular family by the product of its diagonal factors. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]

open Polynomial

/-- The factors may repeat. The vanishing is proved one coordinate at
a time in the specified order. -/
theorem triangular_product {U : Type} [AddCommGroup U] [Module ℝ U]
    (M : Module.End ℝ U) (q : U →ₗ[ℝ] (ι → ℝ)) (x : ι → ℝ)
    (v : U) (S : Submodule ℝ U) (hv : v ∈ S) (hM : ∀ w ∈ S, M w ∈ S)
    (ht : ∀ w ∈ S, ∀ i, (∀ j < i, q w j = 0) → q (M w) i = x i * q w i) :
    q (aeval M (∏ i, ((X : ℝ[X]) - C (x i))) v) = 0 := by
  let P := fun s : Finset ι ↦ ∏ i ∈ s, ((X : ℝ[X]) - C (x i))
  have hp (i : ι) : ∀ s : Finset ι, (∀ j ≤ i, j ∈ s) →
      ∀ w ∈ S, q (aeval M (P s) w) i = 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro s hs w hw
      have eq : P s = (X - C (x i)) * P (s.erase i) :=
        (mul_prod_erase _ _ (hs i le_rfl)).symm
      have he : ∀ t : Finset ι, aeval M (P t) w ∈ S := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa [P] using hw
        | @insert j t hj ih' =>
          have e : P (insert j t) = (X - C (x j)) * P t := prod_insert hj
          rw [e,map_mul,map_sub,aeval_X,aeval_C,Module.End.mul_apply,
            LinearMap.sub_apply,Algebra.algebraMap_eq_smul_one,
            LinearMap.smul_apply,Module.End.one_apply]
          exact S.sub_mem (hM _ ih') (S.smul_mem _ ih')
      have hz := ht _ (he (s.erase i)) i (fun j hj ↦
        ih j hj _ (fun k hk ↦ mem_erase.mpr
          ⟨(hk.trans_lt hj).ne,hs k (hk.trans hj.le)⟩) w hw)
      rw [eq,map_mul,map_sub,aeval_X,aeval_C,Module.End.mul_apply,
        LinearMap.sub_apply,Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
        Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hz,sub_self]
  exact funext fun i ↦ hp i univ (fun _ _ ↦ mem_univ _) v hv

end BalancedTrace

end ClassicalFPP
