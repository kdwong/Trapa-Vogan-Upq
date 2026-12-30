import Upq.PriorLimit

/-! # Isolation of the last nonzero block coefficient -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Finset
variable {n : ℕ} {A : Order n} {D : Rows} {γ : Weight n} {i j : Fin n}
namespace Order
variable {z : ℝ} {p : Fin n → ℝ}
variable {s : ℤ} {r : ℕ → ℝ} {P : Prop}
    (ha : Antitone A.γ) (hb : A.Above s)
    (hp : ∀ i j, i < j → A.γ i = A.γ j → p i = p j)
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, 0 < r k) (hu : ∀ k, r k < 1)
include ha hb hp hr hn hu

theorem diagonal_limit_iff (j : Fin n) (hj : p j ≠ 0)
    (hi : ∀ i < j, BlockEnd A.γ i → CountBound P (A.initial i) s) :
    FiniteLimit P (fun k ↦ r k * A.diagonalSum p j (s+r k)) ↔
      CountBound P (A.initial j) s := by
  have h₀ := prior_limit ha hb hp hr hn hu j hi
  have h₁ := coefficient_limit hb hr p j
  have h₂ : A.coefficient p j s ≠ 0 := div_ne_zero hj (hb.ne j)
  rw [← ratio_limit hr (fun k ↦ (hn k).ne'),← FiniteLimit.mul_iff (x := fun k ↦ r k * ratio (A.initial j) (s+r k)) h₁ h₂]
  constructor
  · intro h
    exact (h.sub h₀).congr (fun k ↦ by simp only [prior]; ring)
  · intro h
    exact (h.add h₀).congr (fun k ↦ by simp only [prior]; ring)

omit ha hb hp hr hn hu in
theorem mass_sum {L : Space n} (ha : Antitone A.γ) (hl : L.Simple (A.γ-box j))
    {w : L.Bundle} (hw : w ∈ L.defining.weight A.γ)
    (hk : ∀ i k, i < k → L.defining.E i k w = 0) (h₀ : w ≠ 0) (z : ℝ) :
    A.diagonalSum (L.mass w) j z =
      ∑ i, L.mass w i * (entry A.upperEnd z i * entry A.lowerEnd z i) := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  have hv := (Space.greatest_component ha hl hw hk h₀).2 i (lt_of_not_ge
    (fun h ↦ hi (mem_Iic.mpr h)))
  simp [term,Space.mass,hv]

end Order
end Upq.Angular
