import Upq.PartialSums
import ClassicalFPP.UnitaryBlockRows
import ClassicalFPP.SectionFourUnitaryBlockSites
import AlgebraicFPP.UnitaryOrientedCompactRows

/-! # Centers and shifted entries of a Wong–Zhang block -/

noncomputable section
open Finset ClassicalFPP ClassicalFPP.UnitaryRows ClassicalFPP.SectionFour
namespace Upq.Blocks

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

def label : Index p q → Fin d.length := Sum.elim d.topBlock d.bottomBlock

def width (k : Fin d.length) : ℝ := (d.block k).topSize + ((d.block k).bottomSize : ℝ)

def edge (k : Fin d.length) := d.costGrade k + width d k / 2

def offset (k : Fin d.length) := (d.block k).orientationOffset

theorem width_nonneg (k : Fin d.length) : 0 ≤ width d k := by
  unfold width
  positivity

theorem edge_increasing (hd : d.IsValid) : StrictMono (edge d) := by
  intro i j hij
  have hj := width_nonneg d j
  unfold edge width UnitaryBlockDatum.costGrade
  unfold width at hj
  rw [unitaryDatum_rhoRadical_lowerSize d hd i,unitaryDatum_rhoRadical_lowerSize d hd j]
  linarith only [hd.2.1 hij,unitaryDatumLowerSize_step d i j hij,hj]

/-- The first upper entry of a block, even after reversal of its
orientation, is at least the upper edge minus three halves. -/
theorem first_top_bound (hd : d.IsValid) (i : Fin p)
    (hi : ∀ j, j < i → d.topBlock j ≠ d.topBlock i) (x : ℝ)
    (hx : x = d.lowestWeight.top i ∨ x = d.lowestWeight.top i - 2 * offset d (d.topBlock i)) :
    edge d (d.topBlock i) - 3/2 ≤ x + p - 1 - 2 * i.val := by
  let s := univ.filter (fun j ↦ d.topBlock j = d.topBlock i)
  have hc := hd.2.2.1 (d.topBlock i)
  have hm : i ∈ s := by simp [s]
  have hp : 0 < (d.block (d.topBlock i)).topSize := hc ▸ card_pos.mpr ⟨i,hm⟩
  have he : s.orderEmbOfFin hc ⟨0,hp⟩ = i := by
    rw [orderEmbOfFin_zero]
    exact le_antisymm (min'_le _ _ hm)
      (le_of_not_gt fun h ↦ hi _ h (mem_filter.mp (min'_mem s ⟨i,hm⟩)).2)
  have hs := unitaryDatum_top_progression d hd (d.topBlock i) ⟨0,hp⟩
  rw [he] at hs
  simp only [unitaryTopSite,unitaryBlockTopProgression,Nat.cast_zero,mul_zero,sub_zero] at hs
  obtain ⟨h₁,h₂⟩ := blockRowImbalance_endpoints _ (hd.1 (d.topBlock i)) false
  simp only [blockRowImbalance, blockRowOrientation, blockRowSize,
    Bool.not_false, Bool.false_eq_true, if_false, if_true] at h₁ h₂
  unfold edge width UnitaryBlockDatum.costGrade
  unfold offset at hx
  rcases hx with hx | hx <;> linarith

theorem bottom_bound (hd : d.IsValid) (j : Fin q) (x : ℝ)
    (hx : x = d.lowestWeight.bottom j ∨ x = d.lowestWeight.bottom j - 2 * -offset d (d.bottomBlock j)) :
    x + q - 1 - 2 * j.val ≤ edge d (d.bottomBlock j) - 1/2 := by
  let s := univ.filter (fun i ↦ d.bottomBlock i = d.bottomBlock j)
  have hc := hd.2.2.2.1 (d.bottomBlock j)
  obtain ⟨t,he⟩ : j ∈ Set.range (s.orderEmbOfFin hc) := by simp [s]
  have hs := unitaryDatum_bottom_progression d hd (d.bottomBlock j) t
  rw [he] at hs
  unfold unitaryBottomSite unitaryBlockBottomProgression at hs
  have ht : (0 : ℝ) ≤ t.val := Nat.cast_nonneg _
  obtain ⟨h₁,h₂⟩ := blockRowImbalance_endpoints _ (hd.1 (d.bottomBlock j)) false
  simp only [blockRowImbalance, blockRowOrientation, blockRowSize,
    Bool.not_false, Bool.false_eq_true, if_false, if_true] at h₁ h₂
  unfold edge width UnitaryBlockDatum.costGrade
  unfold offset at hx
  rcases hx with hx | hx <;> linarith

end Upq.Blocks
