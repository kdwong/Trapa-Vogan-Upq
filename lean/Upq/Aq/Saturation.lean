import Upq.Aq.Parameters
import Upq.UnmatchedWeights
import Upq.Translation

/-! # Exhaustion of the single entries in the large upper rank

The hypothesis concerns the set of coordinates only. The paired
entries may have arbitrary repetitions. -/

noncomputable section
open ClassicalFPP Multiset
namespace Upq.Aq

/-- At signature (q+h,q) the coordinates of ρ_h are q through q+h−1. -/
def Window (q h : ℕ) (L : Multiset ℤ) : Prop :=
  ∀ z ∈ L, (q:ℤ) ≤ z ∧ z < (q:ℤ) + h

namespace Blocks

def singles (D : Blocks) := (D.filter (fun b ↦ b.bottomSize < b.topSize)).map
  UnitaryBlock.twiceContent
def negatives (D : Blocks) := (D.filter (fun b ↦ b.topSize < b.bottomSize)).map
  UnitaryBlock.twiceContent

def paired (D : Blocks) : Multiset Angular.Character :=
  D.bind fun b ↦ Finset.univ.val.map fun i ↦ (b.twiceContent,b.exponent i)

def steps (h : ℕ) := Finset.univ.val.map (Angular.staircase h)

variable {D : Blocks} {p q h : ℕ} {L : Multiset ℤ} {b : UnitaryBlock}

theorem size_diff (hv : b.IsValid) : b.topSize ≤ b.bottomSize + 1 ∧
    b.bottomSize ≤ b.topSize + 1 := by
  have hb := hv.2.1
  split at hb <;> omega

theorem sizes (hD : ∀ b ∈ D, b.IsValid) :
    (D.map UnitaryBlock.topSize).sum = D.paired.card + D.singles.card ∧
    (D.map UnitaryBlock.bottomSize).sum = D.paired.card + D.negatives.card := by
  induction D using Multiset.induction_on with
  | empty => simp [paired,singles,negatives]
  | @cons b D ih =>
    have h := size_diff (hD b (mem_cons_self _ _))
    obtain ⟨ha,hb⟩ := ih (fun a h ↦ hD a (mem_cons_of_mem h))
    simp only [paired,singles,negatives,map_cons,sum_cons,cons_bind,card_add,
      card_map,Finset.card_val,Finset.card_univ,Fintype.card_fin,filter_cons] at *
    split_ifs <;> simp only [card_singleton,card_zero] <;> omega

theorem content_bound (hv : D.Valid p q) (hd : D.Coordinates (p+q) L)
    (hp : p = q+h) (hw : Window q h L) (hb : b ∈ D) :
    |b.twiceContent| < (h:ℤ) := by
  obtain ⟨i,hi,j,hj,hl,hr⟩ := hd.bracket hb (hv.2.2.2 b hb).1
  have := hw i hi
  have := hw j hj
  rw [abs_lt]
  omega

theorem steps_iff {t : ℤ} :
    t ∈ steps h ↔ |t| < (h:ℤ) ∧ (t + h + 1) % 2 = 0 := by
  simp only [abs_lt,steps,mem_map,Finset.mem_val,Finset.mem_univ,true_and,Angular.staircase]
  constructor
  · rintro ⟨i,rfl⟩
    omega
  · intro ht
    exact ⟨⟨((h:ℤ)-1-t).toNat / 2,by omega⟩,by dsimp; omega⟩

theorem single_shape (hv : b.IsValid) (hs : b.bottomSize < b.topSize) :
    b.shape = .trapezoid := by
  have h := hv.2.1
  cases e : b.shape <;> simp [e] at h ⊢ <;> omega

theorem singles_le (hv : D.Valid p q) (hp : p = q+h)
    (hw : ∀ b ∈ D, |b.twiceContent| ≤ (h:ℤ)) : D.singles ≤ steps h := by
  have hn : D.singles.Nodup :=
    nodup_of_le (map_le_map (filter_le _ _)) hv.2.2.1
  apply (le_iff_subset hn).mpr
  intro t ht
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ht
  obtain ⟨hb,hs⟩ := mem_filter.mp hb
  obtain ⟨h₁,h₂⟩ := hv.2.2.2 b hb
  have he := single_shape h₁ hs
  simp only [he,reduceCtorEq,if_false] at h₂
  have := abs_le.mp (hw b hb)
  exact steps_iff.mpr ⟨by rw [abs_lt]; omega,by omega⟩

/-- All unpaired positions are in the upper row. The paired contents
may reach the endpoints of the closed interval. -/
structure Centered (D : Blocks) (h : ℕ) : Prop where
  full : D.singles = steps h
  none : D.negatives = 0
  shapes : ∀ b ∈ D, ¬ b.IsParallelogram
  bound : ∀ b ∈ D, |b.twiceContent| ≤ (h:ℤ)

theorem centered (hv : D.Valid p q) (hp : p = q+h)
    (hw : ∀ b ∈ D, |b.twiceContent| ≤ (h:ℤ)) : D.Centered h := by
  have hs := singles_le hv hp hw
  have he : (steps h).card = h := by simp [steps]
  obtain ⟨ha,hb⟩ := sizes (D := D) (fun b h ↦ (hv.2.2.2 b h).1)
  rw [hv.1] at ha
  rw [hv.2.1] at hb
  have hh := card_le_card hs
  have hf := eq_of_le_of_card_le hs (by omega)
  refine ⟨hf,card_eq_zero.mp (by omega),?_,hw⟩
  intro b hmem hpar
  obtain ⟨_,hr⟩ := hv.2.2.2 b hmem
  have hne : b.shape ≠ .rectangle := by
    rcases hpar with h|h <;> simp [h]
  rw [if_neg hne] at hr
  have := abs_le.mp (hw b hmem)
  have ht : b.twiceContent ∈ steps h := steps_iff.mpr ⟨by rw [abs_lt]; omega,by omega⟩
  rw [← hf] at ht
  obtain ⟨c,hc,heq⟩ := mem_map.mp ht
  obtain ⟨hc,hs⟩ := mem_filter.mp hc
  have hn := hv.2.2.1
  obtain rfl := (nodup_map_iff_inj_on (Nodup.of_map _ hn)).mp hn c hc b hmem heq
  have ht := single_shape (hv.2.2.2 c hc).1 hs
  rcases hpar with h|h <;> simp [ht] at h

theorem Centered.card (hs : D.Centered h) (hv : D.Valid p q) :
    D.paired.card = q := by
  have he := (sizes (D := D) fun b hb ↦ (hv.2.2.2 b hb).1).2
  simpa [hv.2.1,hs.none] using he.symm

structure Saturated (D : Blocks) (h : ℕ) : Prop where
  centered : D.Centered h
  bound : ∀ b ∈ D, |b.twiceContent| < (h:ℤ)

theorem saturate (hv : D.Valid p q) (hd : D.Coordinates (p+q) L)
    (hp : p = q+h) (hw : Window q h L) : D.Saturated h :=
  ⟨centered hv hp (fun _ hb ↦ (content_bound hv hd hp hw hb).le),
    fun _ hb ↦ content_bound hv hd hp hw hb⟩

end Blocks
end Upq.Aq
