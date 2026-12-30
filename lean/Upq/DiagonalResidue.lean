import Upq.FirstResidue
import Upq.ScalarOrder
import Upq.DiagonalLimit
import Upq.CutPrefix

/-! # The scalar in (36) at a lattice point -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
open Filter Topology
variable {s b : ℤ} {j : Fin n}

namespace Opposition
variable (ht : tests D) (ha : A.Presents D) (hb : AtMost b D) (hc : b+1 < 2*s)
include ht ha hb hc

omit ht ha hb hc in
theorem approach : ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
    (∀ k, 0 < r k) ∧ ∀ k, r k < 1 := by
  refine ⟨fun k ↦ 1 / (↑(k+1) + 1 : ℝ),?_,?_,?_⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_atTop_mono (fun k ↦ Nat.le_succ k) tendsto_id)
  · intro k
    positivity
  · intro k
    have h : (1:ℝ) < ↑(k+1)+1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (div_lt_one (zero_lt_one.trans h)).mpr h

omit ht in
theorem above_bound : A.Above s := by
  intro i
  have h : A.γ i ≤ b := hb _ (Order.row_mem ha i)
  exact_mod_cast (show A.γ i + 1 < 2*s by omega)

theorem diagonal_residue_nonnegative (hl : L.Simple (A.γ-box j))
    {w : L.Bundle} (hw : w ∈ L.defining.weight A.γ)
    (hk : ∀ i k, i < k → L.defining.E i k w = 0) (h₀ : w ≠ 0) :
    ∃ (r : ℕ → ℝ) (a : ℝ), Tendsto r atTop (𝓝 0) ∧
      (∀ k, 0 < r k) ∧ (∀ k, r k < 1) ∧
      Tendsto (fun k ↦ r k * A.diagonalSum (L.mass w) j (s+r k)) atTop (𝓝 a) ∧
      0 ≤ a ∧ (a = 0 ↔ ∃ x ∈ L.defining.weight A.γ,
        A.H L.defining (A.P L s x) = A.H L.defining w) := by
  obtain ⟨r,hr,hn,hu⟩ := approach
  have hz (k) : A.Off (s+r k) :=
    ⟨fun i ↦ offset_off s (hn k) (hu k) _,fun i ↦ offset_off s (hn k) (hu k) _⟩
  choose y hy he using fun k ↦ (hz k).solve hl.rational hw
  have hd : Subtract A.γ (A.γ-box j) := ⟨hl.dominant,j,rfl⟩
  have hc' : (b:ℝ)+1 < 2*(s:ℝ) := by exact_mod_cast hc
  obtain ⟨φ,a,hφ,hf,hnn,hg⟩ := first_residue_nonnegative ht ha hb hd hl hc' hw hk hr
    (fun k ↦ (hn k).ne') hy he
  refine ⟨r ∘ φ,a,hr.comp hφ.tendsto_atTop,fun k ↦ hn _,fun k ↦ hu _,hf.congr ?_,hnn,hg⟩
  intro k
  rw [Order.mass_sum ha.2.1 hl hw hk h₀,Order.scalar_order ha.2.1 hl.rational hw hk
    (hz (φ k)) (he _)]
  rfl

end Opposition
end Upq.Angular
