import ClassicalFPP.SymplecticSpectralGap
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Multiset.Filter

/-! Untruncated site contents and removal of an earlier complementary multiset. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

/-- The untruncated content of a real site, counting all multiplicities. -/
def unitarySiteContent (sites : Multiset ℝ) (x : ℝ) : ℝ :=
  x - 1 - ((sites.filter (· < x)).card : ℝ) - ((sites.count x - 1 : ℕ) : ℝ) / 2

/-- Mapping the universal multiset on a sum separates the two summands. -/
theorem multiset_map_univ_sum {I J A : Type*} [Fintype I] [Fintype J]
    (f : I ⊕ J → A) :
    Finset.univ.val.map f =
      Finset.univ.val.map (fun i ↦ f (.inl i)) + Finset.univ.val.map (fun j ↦ f (.inr j)) := by
  change ((Finset.univ.val : Multiset I).disjSum (Finset.univ.val : Multiset J)).map f = _
  exact Multiset.map_disjSum f

/-- Translation of the retained sites and removal of sites strictly
below them change the untruncated content by the corresponding scalar. -/
theorem unitarySiteContent_earlier_complement
    (all inside outside : Multiset ℝ) (offset x : ℝ)
    (hall : all = inside.map (fun y ↦ y + offset) + outside)
    (hbelow : ∀ y ∈ outside, y < x + offset) :
    unitarySiteContent all (x + offset) =
      unitarySiteContent inside x + offset - (outside.card : ℝ) := by
  have hf : ((inside.map (fun y ↦ y + offset)).filter (· < x + offset)).card =
      (inside.filter (· < x)).card := by
    simp only [Multiset.filter_map, Function.comp_def, add_lt_add_iff_right, Multiset.card_map]
  have hc : (inside.map (fun y ↦ y + offset)).count (x + offset) = inside.count x :=
    Multiset.count_map_eq_count' _ _ (fun _ _ h ↦ add_right_cancel h) x
  have ho : outside.count (x + offset) = 0 :=
    Multiset.count_eq_zero.mpr (fun h ↦ (lt_irrefl (x + offset)) (hbelow _ h))
  unfold unitarySiteContent
  rw [hall, Multiset.filter_add, Multiset.card_add, hf,
    Multiset.filter_eq_self.mpr hbelow, Multiset.count_add, hc, ho, add_zero]
  push_cast
  ring

/-- The original nonnegative content is the positive part of the
untruncated content after the natural sites are embedded in the reals. -/
theorem splitSymplecticContent_eq_max_unitarySiteContent
    (sites : Multiset ℕ) (b : ℕ) :
    splitSymplecticContent sites b =
      max 0 (unitarySiteContent (sites.map (fun a : ℕ ↦ (a : ℝ))) (b : ℝ)) := by
  have hc := Multiset.count_map_eq_count' (fun a : ℕ ↦ (a : ℝ)) sites Nat.cast_injective b
  unfold splitSymplecticContent unitarySiteContent
  rw [hc]
  simp only [Multiset.filter_map, Function.comp_def, Nat.cast_lt, Multiset.card_map]

end ClassicalFPP.SectionFour
