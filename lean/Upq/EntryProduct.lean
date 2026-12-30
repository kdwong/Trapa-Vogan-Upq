import Upq.AngularPrefix
import Upq.LowerTriangle

/-! # Products of the diagonal factors in equation (36) -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Finset
variable {n : ℕ} {A : Order n} {D : Rows} {γ : Weight n} {i j : Fin n}

def OffLattice (z : ℝ) := ∀ a : ℤ, z ≠ a

theorem offset_off {r : ℝ} (s : ℤ) (hr : 0 < r) (hr' : r < 1) : OffLattice (s+r) := by
  intro a he
  have h : (s:ℝ) < a := by linarith
  have h' : (a:ℝ) < s+1 := by linarith
  have h₁ : s < a := by exact_mod_cast h
  have h₂ : a < s+1 := by exact_mod_cast h'
  omega

namespace Order
variable (A) (S : Finset (Fin n)) {z : ℝ}

theorem characteristic_selected (z : ℝ) :
    characteristic (endpoints (A.selected S)) z =
      (∏ i ∈ S, (z-A.upperEnd i)) * (∏ i ∈ S, (z-A.lowerEnd i)) := by
  rw [characteristic,endpoints,Multiset.map_add,Multiset.prod_add,selected]
  simp only [Multiset.map_map]
  rfl

theorem single_ratio (a : Fin n → ℤ) (hz : OffLattice z) :
    (∏ i ∈ S, (z-1-a i)) / (∏ i ∈ S, (z-a i)) =
      ∏ i ∈ S, (1 - (z-a i)⁻¹) := by
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  have h := sub_ne_zero.mpr (hz (a i))
  field_simp
  ring

theorem selected_ratio (hz : OffLattice z) :
    ratio (A.selected S) z = (∏ i ∈ S, (1 - (z-A.upperEnd i)⁻¹)) *
      ∏ i ∈ S, (1 - (z-A.lowerEnd i)⁻¹) := by
  rw [ratio,characteristic_selected,characteristic_selected,← div_mul_div_comm,
    single_ratio S _ hz,single_ratio S _ hz]

def diagonal (i : Fin n) (z : ℝ) : ℝ := (z - A.upperEnd i) * (z - A.lowerEnd i)

theorem entry_pair (hz : OffLattice z) (i : Fin n) :
    entry A.upperEnd z i * entry A.lowerEnd z i =
      ratio (A.selected (Iio i)) z / A.diagonal i z := by
  rw [entry,entry,selected_ratio A _ hz,diagonal,div_eq_mul_inv,mul_inv]
  ring

theorem diagonal_difference (i : Fin n) (z : ℝ) :
    A.diagonal i (z-1) - A.diagonal i z = A.γ i + 1 - 2*z := by
  simp only [diagonal,upperEnd,lowerEnd,γ,Row.γ,Int.cast_add]
  ring

end Order
end Upq.Angular
