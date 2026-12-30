import AlgebraicFPP.UnitaryMinimumRows
import Upq.BlockCenter
import Upq.Degree

/-! # Transfer of the block inequalities to a specified lowest type -/

noncomputable section
open Finset ClassicalFPP
namespace Upq.Blocks
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

def base (hd : d.IsValid) : Dominant p q := ⟨d.lowestWeight, hd.2.2.2.2.2.2⟩

/-- The partial sums of τ relative to the lowest type of the induction. -/
def Dominates (τ : UnitaryWeight p q) : Prop :=
  ∀ k : ℕ, sumOn d.lowestWeight (above (label d) k) ≤ sumOn τ (above (label d) k)

/-- Consequences of equality of the lowest norms. -/
structure Equality (τ : UnitaryWeight p q) : Prop where
  partialSums : ∀ k : ℕ, sumOn τ (above (label d) k) = sumOn d.lowestWeight (above (label d) k)
  topConstant : ∀ i j, d.topBlock i = d.topBlock j → τ.top i = τ.top j
  bottomConstant : ∀ i j, d.bottomBlock i = d.bottomBlock j → τ.bottom i = τ.bottom j
  topChoice : ∀ i, τ.top i = d.lowestWeight.top i ∨
    τ.top i = d.lowestWeight.top i - 2 * offset d (d.topBlock i)
  bottomChoice : ∀ j, τ.bottom j = d.lowestWeight.bottom j ∨
    τ.bottom j = d.lowestWeight.bottom j - 2 * -offset d (d.bottomBlock j)

theorem equality_of_lowest (hd : d.IsValid) (τ : Dominant p q)
    (hp : Dominates d τ.val) (ht : total τ.val = total d.lowestWeight)
    (hcost : τ.val.cost ≤ d.lowestWeight.cost) : Equality d τ.val := by
  let diff := fun i ↦ Upq.entry τ.val i - Upq.entry d.lowestWeight i
  have htotal : ∑ i, diff i = 0 := by
    rw [show (∑ i, diff i) = total τ.val - total d.lowestWeight from sum_sub_distrib _ _]
    exact sub_eq_zero.mpr ht
  have hpartial (k : ℕ) : 0 ≤ ∑ i ∈ above (label d) k, diff i := by
    simp only [diff, sum_sub_distrib]
    exact sub_nonneg.mpr (hp k)
  obtain ⟨hc, he⟩ := strict_block_sums _ (d.costGrade_strict hd) diff htotal hpartial
  have hr (μ : UnitaryWeight p q) :
      (∑ i, d.costGrade (label d i) * Upq.entry μ i) = d.rowEvaluation μ d.costGrade := by
    simp_rw [mul_comm (d.costGrade _)]
    exact Fintype.sum_sum_type _
  simp only [diff,mul_sub,sum_sub_distrib,hr] at hc he
  have eq : d.rowEvaluation d.lowestWeight d.costGrade = d.rowEvaluation τ.val d.costGrade :=
    le_antisymm (sub_nonneg.mp hc) (by linarith [d.cost_support hd τ.val τ.property])
  obtain ⟨s,t,h₁,h₂⟩ := d.minimum_rows hd τ.val τ.property eq hcost
  refine ⟨fun k ↦ ?_,fun i j h ↦ ?_,fun i j h ↦ ?_,fun i ↦ ?_,fun j ↦ ?_⟩
  · have hz := he (sub_eq_zero.mpr eq.symm) k
    simpa only [sub_eq_zero,sumOn] using hz
  · rw [h₁,h₁,h]
  · rw [h₂,h₂,h]
  · rw [h₁,d.orient_top_row hd]
    change _ = d.topRowValue _ ∨ _ = d.topRowValue _ - 2 * offset d _
    split
    · right
      unfold UnitaryBlockDatum.topRowValue offset
      linarith only [(d.costGrade_rows hd (d.topBlock i)).1]
    · exact Or.inl rfl
  · rw [h₂,d.orient_bottom_row hd]
    change _ = d.bottomRowValue _ ∨ _ = d.bottomRowValue _ - 2 * -offset d _
    split
    · right
      unfold UnitaryBlockDatum.bottomRowValue offset
      linarith only [(d.costGrade_rows hd (d.bottomBlock j)).2]
    · exact Or.inl rfl

/-- The initial union inequalities, once proved for the lowest type used
in the induction, hold for every prescribed lowest type. -/
theorem transfer_to_specified (D : Datum) (e : UnitaryBlockDatum D.p D.q)
    (hd : e.IsValid) (ho : D.G.Occurs D.X (base e hd))
    (hp : ∀ μ : D.Weight, D.G.Occurs D.X μ → Dominates e μ.val) :
    Equality e D.τ.val ∧ ∀ k : ℕ, D.Cut (above (label e) k) := by
  have h := equality_of_lowest e hd D.τ (hp D.τ D.lowest.1)
    (D.G.total_eq D.X (μ := D.τ) (τ := base e hd) D.integral D.lowest.1 ho)
    (D.lowest.2 (base e hd) ho)
  exact ⟨h, fun k μ hμ ↦ (h.partialSums k).trans_le (hp μ hμ k)⟩

end Upq.Blocks
