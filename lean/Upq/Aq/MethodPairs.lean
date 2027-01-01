import Upq.Aq.Saturation
import Upq.Aq.BlockWitness
import Upq.Aq.Arrays

/-! # The complex characters and the unpaired compact entries in Method II -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Blocks
open Angular Pf
variable {p q h : ℕ} (d : UnitaryBlockDatum p q)

/-- Each paired position, including repetitions and zero exponents. -/
abbrev PairedSlot := Σ k : Fin d.length, Fin (min (d.block k).topSize (d.block k).bottomSize)

abbrev UpperSlot := {k : Fin d.length // (d.block k).bottomSize < (d.block k).topSize}

def characterAt (i : PairedSlot d) : Character :=
  ((d.block i.1).twiceContent,(d.block i.1).exponent i.2)

theorem paired_slots : enum (characterAt d) = (unordered d).paired := by
  rw [paired,unordered,← Fin.univ_val_map,Multiset.bind_map,enum]
  change (univ.val.bind fun k : Fin d.length ↦
    univ.val.map (Sigma.mk (β := fun i ↦ Fin (min (d.block i).topSize
      (d.block i).bottomSize)) k)).map _ = _
  simp only [Multiset.map_bind,Multiset.map_map]
  rfl

theorem upper_slots :
    enum (fun i : UpperSlot d ↦ (d.block i.val).twiceContent) = (unordered d).singles := by
  let f := fun k : Fin d.length ↦ (d.block k).bottomSize < (d.block k).topSize
  have h := univ_val_map_subtype_val f
  rw [singles,unordered,← Fin.univ_val_map,Multiset.filter_map,Multiset.map_map]
  rw [← filter_val]
  change _ = (univ.filter f).val.map (UnitaryBlock.twiceContent ∘ d.block)
  rw [← h,Multiset.map_map]
  rfl

variable {d} {γ : Weight q} {ν : Fin q → ℝ}

theorem matched_characters (he : characters γ ν = (unordered d).paired) :
    ∃ e : Fin q ≃ PairedSlot d, (fun i ↦ (characterAt d (e i)).1) = γ ∧
      (fun i ↦ 2 * (characterAt d (e i)).2) = 2 • ν := by
  obtain ⟨e,he⟩ := match_entries (he.trans (paired_slots d).symm)
  refine ⟨e,funext fun i ↦ congrArg Prod.fst (he i),funext fun i ↦ ?_⟩
  rw [he i,Pi.smul_apply,two_smul,two_mul]

theorem matched_upper (he : (unordered d).singles = steps h) :
    ∃ e : Fin h ≃ UpperSlot d, ∀ i,
      (d.block (e i).val).content = ((0 : Weight h) i : ℝ) + rho h i := by
  obtain ⟨e,he⟩ := match_entries (he.symm.trans (upper_slots d).symm)
  refine ⟨e,fun i ↦ ?_⟩
  rw [UnitaryBlock.content,he i]
  simp [staircase,rho]

theorem no_lower (he : (unordered d).negatives = 0) (k : Fin d.length) :
    (d.block k).bottomSize ≤ (d.block k).topSize := by
  by_contra! h
  have hb : d.block k ∈ unordered d := Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k,rfl⟩)
  have hm : (d.block k).twiceContent ∈ (unordered d).negatives :=
    Multiset.mem_map.mpr ⟨_,Multiset.mem_filter.mpr ⟨hb,h⟩,rfl⟩
  rw [he] at hm
  exact Multiset.notMem_zero _ hm

end Upq.Aq.Blocks

end
