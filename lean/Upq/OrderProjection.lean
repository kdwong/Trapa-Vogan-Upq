import Upq.TensorResolution
import Upq.AngularSides
import Upq.FrontOrientation

/-! # The projection on pairs in increasing radial order -/

noncomputable section
open LinearMap Finset
open scoped TensorProduct
namespace Upq.Angular.Sides
open Interlacing
variable {n a b : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (S : Sides n a b) (A : Order n) (π : Fin a → Module.End ℂ V) (ρ : Fin b → Module.End ℂ W)

def orderProj : Module.End ℂ (V ⊗[ℂ] W) :=
  ∑ i, ∑ k, if A.earlier (S.left i) (S.right k) then TensorProduct.map (π i) (ρ k) else 0

theorem orderProj_apply (x : V) (y : W) :
    S.orderProj A π ρ (x ⊗ₜ[ℂ] y) =
      ∑ i, ∑ k, if A.earlier (S.left i) (S.right k) then π i x ⊗ₜ[ℂ] ρ k y else 0 := by
  simp only [orderProj,LinearMap.sum_apply]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
  split
  · exact TensorProduct.map_tmul _ _ _ _
  · rfl

variable {π ρ} (hp : Resolution π) (hq : Resolution ρ)
include hp hq

theorem at_pair (i k) (x : V) (y : W) :
    S.orderProj A π ρ (π i x ⊗ₜ[ℂ] ρ k y) =
    if A.earlier (S.left i) (S.right k) then π i x ⊗ₜ[ℂ] ρ k y else 0 := by
  rw [orderProj_apply,sum_eq_single i]
  · rw [sum_eq_single k,hp.project,hq.project]
    · intro j _ hj
      simp [hq.disjoint hj]
    · simp
  · intro j _ hj
    simp [hp.disjoint hj]
  · simp

theorem left_entry (i k) (x : V) (y : W) :
    onLeft W (π i) (S.orderProj A π ρ (x ⊗ₜ[ℂ] ρ k y)) =
    if A.earlier (S.left i) (S.right k) then π i x ⊗ₜ[ℂ] ρ k y else 0 := by
  conv_lhs => rw [← hp.total x,TensorProduct.sum_tmul,map_sum,map_sum]
  rw [sum_eq_single i]
  · rw [S.at_pair A hp hq]
    split
    · rw [onLeft_apply,hp.project]
    · rw [map_zero]
  · intro j _ hj
    rw [S.at_pair A hp hq]
    split
    · rw [onLeft_apply,hp.disjoint hj.symm,TensorProduct.zero_tmul]
    · rw [map_zero]
  · simp

theorem right_entry (i k) (x : V) (y : W) :
    onRight V (ρ k) (S.orderProj A π ρ (π i x ⊗ₜ[ℂ] y)) =
    if A.earlier (S.left i) (S.right k) then π i x ⊗ₜ[ℂ] ρ k y else 0 := by
  conv_lhs => rw [← hq.total y,TensorProduct.tmul_sum,map_sum,map_sum]
  rw [sum_eq_single k]
  · rw [S.at_pair A hp hq]
    split
    · rw [onRight_apply,hq.project]
    · rw [map_zero]
  · intro j _ hj
    rw [S.at_pair A hp hq]
    split
    · rw [onRight_apply,hq.disjoint hj.symm,TensorProduct.tmul_zero]
    · rw [map_zero]
  · simp

end Upq.Angular.Sides
