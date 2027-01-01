import Upq.Aq.TemperedWeight
import Upq.Aq.StationaryBlocks

/-! # Deleting the strictly positive pairs in the ordered datum -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n : ℕ} {d e : UnitaryBlockDatum p q}

variable {r s : ℕ} {f : UnitaryBlockDatum r s}

/-- Keep the unpaired positions and all exponent-zero pairs, in their
original blocks, with the orientation retained. -/
def Residual (d : UnitaryBlockDatum p q) (f : UnitaryBlockDatum r s) : Prop :=
  f.IsValid ∧ ∃ σ : Fin f.length → Fin d.length, StrictMono σ ∧
    (∀ k, (∃ j, σ j = k) ↔ survives (d.block k)) ∧
    ∀ j, f.block j = stationary (d.block (σ j))

theorem Residual.blocks (hd : d.IsValid) (h : Residual d f) :
    unordered f = (unordered d).tempered := by
  obtain ⟨hf,σ,_,he,hf'⟩ := h
  apply le_antisymm
  · apply (Multiset.le_iff_subset (valid hf).2.2.1.of_map).mpr
    intro b hb
    obtain ⟨j,rfl⟩ := block_index hb
    exact Multiset.mem_bind.mpr ⟨_,block_mem d (σ j),
      (part_iff (hd.1 (σ j))).mpr ⟨(he _).mp ⟨j,rfl⟩,hf' j⟩⟩
  apply (Multiset.le_iff_subset (valid hd).tempered_param.2.2.1.of_map).mpr
  intro b hb
  obtain ⟨a,ha,hb⟩ := Multiset.mem_bind.mp hb
  obtain ⟨k,rfl⟩ := block_index ha
  obtain ⟨hs,hb⟩ := (part_iff (hd.1 k)).mp hb
  obtain ⟨j,rfl⟩ := (he _).mpr hs
  rw [hb,← hf']
  exact block_mem f j

theorem Residual.zero (h : Residual d f) : ZeroSplit f := by
  obtain ⟨_,_,_,_,he⟩ := h
  intro j
  rw [he]
  exact fun _ ↦ rfl

theorem residual_of_eq (hd : d.IsValid) (hf : f.IsValid)
    (h : unordered f = (unordered d).tempered) : Residual d f := by
  have H (j : Fin f.length) :
      ∃ k, survives (d.block k) ∧ f.block j = stationary (d.block k) := by
    have hm := block_mem f j
    rw [h] at hm
    obtain ⟨b,hb,h'⟩ := Multiset.mem_bind.mp hm
    obtain ⟨k,rfl⟩ := block_index hb
    exact ⟨k,(part_iff (hd.1 k)).mp h'⟩
  choose σ hs hb using H
  have hc (j) : (f.block j).twiceContent = (d.block (σ j)).twiceContent :=
    by rw [hb]; rfl
  refine ⟨hf,σ,?_,?_,hb⟩
  · intro j k hjk
    exact (content_strict hd).lt_iff_lt.mp (by
      change (d.block _).twiceContent < (d.block _).twiceContent
      rw [← hc,← hc]
      exact content_strict hf hjk)
  intro k
  constructor
  · rintro ⟨j,rfl⟩
    exact hs j
  intro hk
  have ht : stationary (d.block k) ∈ unordered f := by
    rw [h]
    exact Multiset.mem_bind.mpr ⟨_,block_mem d k,(part_iff (hd.1 k)).mpr ⟨hk,rfl⟩⟩
  obtain ⟨j,hj⟩ := block_index ht
  exact ⟨j,(content_strict hd).injective
    ((hc j).symm.trans (by rw [hj]; rfl))⟩

end Upq.Aq.Blocks
end
