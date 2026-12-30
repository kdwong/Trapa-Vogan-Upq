import Upq.SeparatedTriangles
import Upq.DoubleCoordinates
import Upq.TensorUpper

/-! # Entries between the two columns -/

noncomputable section
open LinearMap
open scoped TensorProduct
namespace Upq.Angular.Sides
open Interlacing
variable {n a b : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (S : Sides n a b) (A : Order n) {π : Fin a → Module.End ℂ V} {ρ : Fin b → Module.End ℂ W}
    (hp : Resolution π) (hq : Resolution ρ)
include hp hq

theorem projected_left (F : Module.End ℂ V) (i k) (z : V ⊗[ℂ] W) :
    onLeft W (π i) (S.orderProj A π ρ (onLeft W F (onRight V (ρ k) z))) =
    if A.earlier (S.left i) (S.right k) then
      onLeft W (π i) (onLeft W F (onRight V (ρ k) z)) else 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [onRight_apply,onLeft_apply,S.left_entry A hp hq,onLeft_apply]
  | add u v hu hv =>
    simp only [map_add,hu,hv]
    split <;> simp

theorem projected_right (G : Module.End ℂ W) (i k) (z : V ⊗[ℂ] W) :
    onRight V (ρ k) (S.orderProj A π ρ (onRight V G (onLeft W (π i) z))) =
    if A.earlier (S.left i) (S.right k) then
      onRight V (ρ k) (onRight V G (onLeft W (π i) z)) else 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [onLeft_apply,onRight_apply,S.right_entry A hp hq,onRight_apply]
  | add u v hu hv =>
    simp only [map_add,hu,hv]
    split <;> simp

end Upq.Angular.Sides
