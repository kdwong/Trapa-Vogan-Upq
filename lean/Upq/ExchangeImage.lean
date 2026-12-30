import Upq.AuxiliaryImage
import Upq.ExchangeIdentity

/-! # The exchange relation at a possibly singular parameter -/

noncomputable section
open Finset
namespace Upq.Aux
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V}
variable (h : TensorPair.MatrixUnits E) {t : ℝ}
include h

theorem through_image {x : Fin n → V} (hx : x ∈ image E t)
    (y : ℝ) (i j : Fin n) :
    (fun k ↦ ((y : ℂ)-t) • P E y i j (x k) + P E y k j (x i)) ∈ image E t := by
  obtain ⟨u,hu,rfl⟩ := hx
  let d := (y : ℂ) - t
  let v := fun k ↦ d • P E y i j (u k)
  have hv : v ∈ fixed E := by
    intro k a b
    unfold v
    rw [map_smul,fixed_entry h y i j (hu k),smul_zero]
  have hw := at_fixed j (total_fixed h y hu i)
  refine ⟨v + atIndex j (total (P E y) u i),(fixed E).add_mem hv hw,?_⟩
  rw [map_add,total_at]
  funext k
  simp only [v,d,Pi.add_apply,total_apply,map_sum,map_smul,smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ (auxiliary_exchange h (hu l) y t i j k l).symm

theorem on_column {v : V} {l : Fin n} (hv : atIndex l v ∈ image E t)
    (y : ℝ) (i j : Fin n) :
    ((y : ℂ)-t) • atIndex l (P E y i j v) +
      (if l = i then (fun k ↦ P E y k j v) else 0) ∈ image E t := by
  convert through_image h hv y i j using 1
  funext k
  simp only [atIndex,Pi.add_apply,Pi.smul_apply]
  split_ifs <;> simp

end Upq.Aux
