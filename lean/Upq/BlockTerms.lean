import Upq.EntryDifference

/-! # Telescoping inside the complete angular blocks -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Finset
variable {n : ℕ} {A : Order n} {D : Rows} {γ : Weight n} {i j : Fin n}
namespace Order
variable {z : ℝ} {p : Fin n → ℝ}

def diagonalSum (A : Order n) (p : Fin n → ℝ) (i : Fin n) (z : ℝ) :=
  ∑ k ∈ Iic i, A.term p k z

/-- The contribution after subtracting the last product term. -/
def prior (A : Order n) (p : Fin n → ℝ) (i : Fin n) (z : ℝ) :=
  A.diagonalSum p i z - ratio (A.initial i) z * A.coefficient p i z

theorem prior_eq (hz : OffLattice z) (hb : A.Above z) (p : Fin n → ℝ) (i : Fin n) :
    A.prior p i z = (∑ k ∈ Iio i, A.term p k z) -
      ratio (A.selected (Iio i)) z * A.coefficient p i z := by
  rw [prior,diagonalSum,Iic_eq_cons_Iio,sum_cons,term_difference hz hb]
  ring

theorem prior_zero {A : Order (n+1)} (hz : OffLattice z) (hb : A.Above z)
    (p : Fin (n+1) → ℝ) : A.prior p 0 z = -A.coefficient p 0 z := by
  rw [prior_eq hz hb,none_smaller]
  simp [selected,ratio,characteristic,endpoints]

theorem prior_step {A : Order (n+1)} (hz : OffLattice z) (hb : A.Above z)
    (p : Fin (n+1) → ℝ) (i : Fin n) :
    A.prior p i.succ z = A.prior p i.castSucc z + ratio (A.initial i.castSucc) z *
      (A.coefficient p i.castSucc z - A.coefficient p i.succ z) := by
  rw [prior_eq hz hb,smaller_successor,prior,diagonalSum,initial]
  ring

theorem coefficient_limit (hb : A.Above z) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (p : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun k ↦ A.coefficient p i (z+r k)) atTop (𝓝 (A.coefficient p i z)) := by
  have ht := (tendsto_const_nhds (x := z)).add hr
  rw [add_zero] at ht
  exact (tendsto_const_nhds (x := p i)).div
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht)) (hb.ne i)

end Order
end Upq.Angular
