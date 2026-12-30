import Upq.CompactTheory

/-! # The two orders of the Pieri rule -/

noncomputable section
open ClassicalFPP
namespace Upq

variable {p q : ℕ}

theorem transfer_unique (τ : UnitaryWeight p q) {i j k l : Index p q}
    (hne : i ≠ j) (he : transfer τ i j = transfer τ k l) : i = k ∧ j = l := by
  have hi := congrArg (fun μ ↦ entry μ i) he
  have hj := congrArg (fun μ ↦ entry μ j) he
  simp only [entry_transfer, if_true, hne, hne.symm, if_false] at hi hj
  constructor
  · by_contra hik
    rw [if_neg hik] at hi
    split at hi <;> linarith
  · by_contra hjl
    rw [if_neg hjl] at hj
    split at hj <;> linarith

theorem reverse_transfer {μ τ : UnitaryWeight p q} {i j : Index p q}
    (he : μ = transfer τ i j) : τ = transfer μ j i := by
  apply entry_injective
  funext k
  rw [he, entry_transfer, entry_transfer]
  ring

theorem singles_transfer (τ : UnitaryWeight p q) (i j : Index p q) :
    singleChange (singleChange τ i (-1)) j 1 = transfer τ j i := by
  apply entry_injective
  funext k
  rw [singleChange_entry, singleChange_entry, entry_transfer]
  simp only [Int.cast_one, Int.cast_neg]
  split_ifs <;> ring

theorem singles_transfer' (τ : UnitaryWeight p q) (i j : Index p q) :
    singleChange (singleChange τ j 1) i (-1) = transfer τ j i := by
  apply entry_injective
  funext k
  rw [singleChange_entry, singleChange_entry, entry_transfer]
  simp only [Int.cast_one, Int.cast_neg]
  split_ifs <;> ring

theorem undo_single (τ : UnitaryWeight p q) (i : Index p q) (z : ℤ) :
    singleChange (singleChange τ i z) i (-z) = τ := by
  apply entry_injective
  funext k
  rw [singleChange_entry, singleChange_entry]
  split_ifs <;> simp

namespace Compact
variable {τ δ κ : Dominant p q} {i j : Index p q}

theorem Step.reverse {z : ℤ} (h : Step z τ κ) : Step (-z) κ τ := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, by rw [hi, undo_single]⟩

theorem Step.negative_then_positive (h : Step (-1) τ κ) (h' : Step 1 κ δ)
    (hne : i ≠ j) (he : δ.val = transfer τ.val j i) :
    κ.val = singleChange τ.val i (-1) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  rw [ha, singles_transfer, he] at hb
  rw [(transfer_unique _ hne.symm hb).2]
  exact ha

theorem Step.positive_then_negative (h : Step 1 τ κ) (h' : Step (-1) κ δ)
    (hne : i ≠ j) (he : δ.val = transfer τ.val j i) :
    κ.val = singleChange τ.val j 1 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  rw [ha, singles_transfer', he] at hb
  rw [(transfer_unique _ hne.symm hb).1]
  exact ha

theorem Step.shares_negative {μ : Dominant p q} (h : Step (-1) μ κ)
    (he : κ.val = singleChange τ.val i (-1)) :
    ∃ k, μ.val = transfer τ.val k i := by
  have h' : Step 1 κ μ := by simpa using h.reverse
  obtain ⟨k,hk⟩ := h'
  exact ⟨k, by rw [hk, he, singles_transfer]⟩

theorem Step.shares_positive {μ : Dominant p q} (h : Step 1 μ κ)
    (he : κ.val = singleChange τ.val j 1) :
    ∃ l, μ.val = transfer τ.val j l := by
  obtain ⟨l,hl⟩ := h.reverse
  exact ⟨l, by rw [hl, he, singles_transfer']⟩

end Compact
end Upq
