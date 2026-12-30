import Upq.EntryProduct

/-! # The difference of consecutive products in (36) -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Finset
variable {n : ℕ} {A : Order n} {D : Rows} {γ : Weight n} {i j : Fin n}
namespace Order
variable {z : ℝ} {p : Fin n → ℝ}

def Above (A : Order n) (z : ℝ) := ∀ i, (A.γ i : ℝ)+1 < 2*z

theorem Above.add {r : ℝ} (h : A.Above z) (hr : 0 < r) : A.Above (z+r) :=
  fun i ↦ by linarith [h i]

theorem Above.ne (h : A.Above z) (i) : (A.γ i : ℝ)+1-2*z ≠ 0 :=
  sub_ne_zero.mpr (h i).ne

theorem initial_ratio (A : Order n) (i : Fin n) (z : ℝ) :
    ratio (A.initial i) z =
      ratio (A.selected (Iio i)) z * (A.diagonal i (z-1) / A.diagonal i z) := by
  have h (w : ℝ) : characteristic (endpoints (A.initial i)) w =
      characteristic (endpoints (A.selected (Iio i))) w * A.diagonal i w := by
    rw [initial,characteristic_selected,Iic_eq_cons_Iio,prod_cons,prod_cons,
      characteristic_selected,diagonal]
    ring
  rw [ratio,h,h,ratio,div_mul_div_comm]

def coefficient (A : Order n) (p : Fin n → ℝ) (i : Fin n) (z : ℝ) :=
  p i / ((A.γ i : ℝ)+1-2*z)

def term (A : Order n) (p : Fin n → ℝ) (i : Fin n) (z : ℝ) :=
  p i * (entry A.upperEnd z i * entry A.lowerEnd z i)

theorem term_difference (hz : OffLattice z) (hb : A.Above z) (p : Fin n → ℝ) (i : Fin n) :
    A.term p i z = A.coefficient p i z *
      (ratio (A.initial i) z - ratio (A.selected (Iio i)) z) := by
  have hd : A.diagonal i z ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hz _)) (sub_ne_zero.mpr (hz _))
  have hn := hb.ne i
  rw [term,A.entry_pair hz,coefficient,initial_ratio,
    sub_eq_iff_eq_add.mp (A.diagonal_difference i z)]
  field_simp
  ring

end Order
end Upq.Angular
