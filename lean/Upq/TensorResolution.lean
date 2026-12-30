import Upq.TensorFactors
import Upq.RadialBlocks

/-! # Decompositions of the identity on a tensor product -/

noncomputable section
open LinearMap Finset
open scoped TensorProduct
namespace Upq.Resolution
open Interlacing
variable {a b : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Fin a → Module.End ℂ V} {ρ : Fin b → Module.End ℂ W}

theorem tensorLeft (h : Resolution π) (W : Type) [AddCommGroup W] [Module ℂ W] :
    Resolution (fun i ↦ onLeft W (π i)) := by
  constructor
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,sum_add_distrib,hz,hw]
    | tmul x y => simp only [onLeft_apply,← TensorProduct.sum_tmul,h.total]
  · intro i j hn z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw,add_zero]
    | tmul x y => rw [onLeft_apply,onLeft_apply,h.disjoint hn,TensorProduct.zero_tmul]

theorem tensorRight (h : Resolution ρ) (V : Type) [AddCommGroup V] [Module ℂ V] :
    Resolution (fun k ↦ onRight V (ρ k)) := by
  constructor
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,sum_add_distrib,hz,hw]
    | tmul x y => simp only [onRight_apply,← TensorProduct.tmul_sum,h.total]
  · intro i j hn z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add,hz,hw,add_zero]
    | tmul x y => rw [onRight_apply,onRight_apply,h.disjoint hn,TensorProduct.tmul_zero]

theorem tensor_zero (hp : Resolution π) (hq : Resolution ρ)
    {F : Module.End ℂ (V ⊗[ℂ] W)}
    (h : ∀ i k x y, F (π i x ⊗ₜ[ℂ] ρ k y) = 0) : F = 0 := by
  apply TensorProduct.ext'
  intro x y
  rw [← hp.total x,← hq.total y]
  simp only [TensorProduct.sum_tmul,TensorProduct.tmul_sum,map_sum,h,sum_const_zero,
    LinearMap.zero_apply]

theorem action (h : Resolution π) (i j) (x : V) :
    π i (π j x) = if i = j then π j x else 0 := by
  split
  · next he => subst i; exact h.project _ _
  · next hn => exact h.disjoint hn _

end Upq.Resolution
