import Upq.DiagonalLimit
import Upq.CutPrefix
import Upq.UniformOccurrences

/-! # Equation (36) for a single angular block -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Finset
variable {n : ℕ} {A : Order n} {D : Rows} {γ : Weight n} {i j : Fin n}
variable {b s a : ℤ} {L : Space n} {w : L.Bundle}
namespace Order
variable (ha : A.Presents D) (h : Uniform b D)
include ha h

theorem angle_eq (i : Fin n) : A.γ i = b := h _ (row_mem ha i)

theorem all_before (hj : BlockEnd A.γ j) (i : Fin n) : i ≤ j := by
  by_contra! hn
  have hh := hj i hn
  rw [angle_eq ha h,angle_eq ha h] at hh
  exact lt_irrefl _ hh

theorem initial_all (hj : BlockEnd A.γ j) : A.initial j = D := by
  have he : Iic j = univ := by
    ext i
    exact iff_of_true (mem_Iic.mpr (all_before ha h hj i)) (mem_univ i)
  rw [initial,he]
  exact ha.1

theorem uniform_sum {p : Fin n → ℝ} (hp : ∀ i, p i = p j) (hj : BlockEnd A.γ j)
    {z : ℝ} (hz : OffLattice z) (hb : A.Above z) :
    A.diagonalSum p j z = (ratio D z - 1) * (p j / ((b:ℝ)+1-2*z)) := by
  have he (i) : A.coefficient p i z = p j / ((b:ℝ)+1-2*z) := by
    rw [coefficient,hp i,angle_eq ha h]
  have hm (k) : A.prior p k z = -(p j / ((b:ℝ)+1-2*z)) := by
    cases n with
    | zero => exact Fin.elim0 k
    | succ n =>
      induction k using Fin.induction with
      | zero => rw [prior_zero hz hb,he]
      | succ i ih => rw [prior_step hz hb,ih,he,he,sub_self,mul_zero,add_zero]
  have hh := hm j
  rw [prior,initial_all ha h hj,he] at hh
  rw [sub_eq_iff_eq_add.mp hh]
  ring

theorem uniform_mass (hj : BlockEnd A.γ j) (hl : L.Rational)
    (hw : w ∈ L.defining.weight A.γ)
    (hk : ∀ i k, i < k → L.defining.E i k w = 0) (i) :
    L.mass w i = L.mass w j := by
  rcases (all_before ha h hj i).eq_or_lt with he|he
  · rw [he]
  · exact Space.mass_eq_of_equal hl hw hk he ((angle_eq ha h i).trans (angle_eq ha h j).symm)

end Order
end Upq.Angular
