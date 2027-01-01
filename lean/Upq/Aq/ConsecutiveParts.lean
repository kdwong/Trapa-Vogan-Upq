import Upq.Aq.InducingContents

/-! # The refinement of an ordered parabolic by the individual blocks -/

noncomputable section
open ClassicalFPP Finset
open ClassicalFPP.SectionFour
open scoped Classical
namespace Upq.Aq.Blocks
open Pf
variable {p q m n : ℕ} {D E : Blocks} {d : UnitaryBlockDatum p q}
variable {r s : ℕ} {e : UnitaryBlockDatum r s}

theorem consecutive (hd : d.IsValid) (A : Fin n → Blocks)
    (hu : ∑ i, A i = unordered d) (ho : ∀ i j, i < j → (A i).earlier (A j)) :
    ∃ t : Fin d.length → Fin n, Antitone t ∧ ∀ k i, t k = i ↔ d.block k ∈ A i := by
  have hex (k : Fin d.length) : ∃ i, d.block k ∈ A i := by
    have H := block_mem d k
    rw [← hu] at H
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp H
    exact ⟨i,hi⟩
  choose t ht using hex
  refine ⟨t,fun i j hij ↦ le_of_not_gt fun he ↦ ?_,fun k i ↦ ⟨?_,?_⟩⟩
  · exact ((content_strict hd).monotone hij).not_gt (ho _ _ he _ (ht i) _ (ht j))
  · rintro rfl
    exact ht k
  intro h
  exact le_antisymm (le_of_not_gt fun he ↦ lt_irrefl _ (ho _ _ he _ h _ (ht k)))
    (le_of_not_gt fun he ↦ lt_irrefl _ (ho _ _ he _ (ht k) _ h))

/-- A consecutive part has the same ordered normalized inducing data
as the smaller Levi factor. This includes all split exponents and the
orientation of each lowest compact type. -/
def Inner (d : UnitaryBlockDatum p q) (t : Fin d.length → Fin n) (i : Fin n)
    (e : UnitaryBlockDatum r s) : Prop :=
  ∃ g : Fin e.length → Fin d.length, StrictMono g ∧
    (∀ k, (∃ j, g j = k) ↔ t k = i) ∧
    ∀ j, e.leviContent j = d.leviContent (g j) ∧
      e.block j = {d.block (g j) with twiceContent := (e.block j).twiceContent}

theorem Restricts.inner (hd : d.IsValid) (he : e.IsValid) {t : Fin d.length → Fin n}
    {i : Fin n} (ht : ∀ k, t k = i ↔ d.block k ∈ D)
    (hs : D ⊆ unordered d)
    (h : (unordered d).Restricts D (unordered e)) : Inner d t i e := by
  obtain ⟨f,hf,hb,hc⟩ := h
  have hget (j : Fin e.length) : ∃ k, t k = i ∧
      {d.block k with twiceContent := f (d.block k).twiceContent} = e.block j := by
    have H := block_mem e j
    rw [← hb] at H
    obtain ⟨b,hm,ha⟩ := Multiset.mem_map.mp H
    obtain ⟨k,rfl⟩ := block_index (hs hm)
    exact ⟨k,(ht k).mpr hm,ha⟩
  choose g hI hB using hget
  have eq (j) : f (d.block (g j)).twiceContent = (e.block j).twiceContent :=
    congrArg UnitaryBlock.twiceContent (hB j)
  refine ⟨g,?_,?_,?_⟩
  · intro j k hjk
    exact (content_strict hd).lt_iff_lt.mp (hf.lt_iff_lt.mp
      ((eq j).symm ▸ (eq k).symm ▸ content_strict he hjk))
  · intro k
    refine ⟨by rintro ⟨j,rfl⟩; exact hI j,fun h ↦ ?_⟩
    have H : {d.block k with twiceContent := f (d.block k).twiceContent} ∈ unordered e := by
      rw [← hb]
      exact Multiset.mem_map.mpr ⟨_,(ht k).mp h,rfl⟩
    obtain ⟨j,hj⟩ := block_index H
    exact ⟨j,(content_strict hd).injective (hf.injective
      ((eq j).trans (congrArg UnitaryBlock.twiceContent hj)))⟩
  intro j
  refine ⟨?_,by rw [← eq j]; exact (hB j).symm⟩
  rw [leviContent_eq he.2.1,leviContent_eq hd.2.1,← eq j,hc _ ((ht _).mp (hI j))]

end Upq.Aq.Blocks
end
