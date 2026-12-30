import Upq.UniformDiagonal
import Upq.HighestSlope

/-! # Slope and squared norm on the lowest Pieri line of a uniform list -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Finset
variable {n : ℕ} {A : Order n} {D : Rows} {γ : Weight n} {i j : Fin n}
variable {b s a : ℤ} {L : Space n} {w : L.Bundle}
namespace Order
variable (ha : A.Presents D) (h : Uniform b D)
include ha h
open scoped InnerProductSpace

theorem length_of_last (hj : BlockEnd A.γ j) : j.val + 1 = n := by
  by_contra hn
  have h' := all_before ha h hj ⟨j.val+1,by omega⟩
  exact (Nat.lt_irrefl _ h')

theorem uniform_difference (hl : L.Simple (A.γ-box j))
    (hw : w ∈ L.defining.weight A.γ)
    (hk : ∀ i k, i < k → L.defining.E i k w = 0) (z u : ℝ) :
    A.P L z w - A.P L u w =
      (((z-u)*(z+u-b-1+n) : ℝ) : ℂ) • w := by
  have hd : Subtract A.γ (A.γ-box j) := ⟨hl.dominant,j,rfl⟩
  obtain ⟨k,he,hs⟩ := Space.highest_slope hl hd ha.2.1 hw hk (z+u)
  have h₁ : Antitone (A.γ - box k) := he ▸ hl.dominant
  have h₂ := length_of_last ha h ((block_end_iff ha.2.1).mpr h₁)
  have h₃ : (k.val : ℝ) + 1 = n := by exact_mod_cast h₂
  rw [A.difference hw,hs,he,Pi.sub_apply,box,if_pos rfl,angle_eq ha h,Int.cast_sub,Int.cast_one,
    smul_smul,Complex.ofReal_mul]
  rw [show z+u-1-((b:ℝ)-1)+k.val = z+u-b-1+n by linarith]

theorem uniform_norm (hj : BlockEnd A.γ j) (hl : L.Rational)
    (hw : w ∈ L.defining.weight A.γ)
    (hk : ∀ i k, i < k → L.defining.E i k w = 0) :
    (⟪w,w⟫_ℂ).re = (n:ℝ) * L.mass w j := by
  rw [L.bundle_inner,Complex.re_sum]
  calc
    _ = ∑ _i : Fin n, L.mass w j :=
      sum_congr rfl fun i _ ↦ uniform_mass ha h hj hl hw hk i
    _ = _ := by simp

end Order
end Upq.Angular
