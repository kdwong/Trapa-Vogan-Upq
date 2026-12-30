import Upq.ListCriterion
import Upq.Aq.LongBlock

/-! # Deleting a leading row above or at the initial endpoint

Theorem 18.1 allows deletion of one row at a time. This avoids
a separate inverse formula at a possibly singular angular block. -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}

namespace Opposition

theorem all_smaller (m : ℕ) : oneSigns.Smaller m :=
  fun T _ ht ↦ list_criterion T ht

theorem delete_positive (hu : Leading u D) (hp : positive (u ::ₘ D)) : positive D :=
  (all_smaller (D.card+2)).delete_leading delete_extreme
    (insert_of_sufficiency strict_insertion) first_insert positive_tests
      restrict_polynomial below_point (by simp) hp hu

theorem full_from_first (hp : positive D) (he : auxiliary D t) : polynomial D t :=
  (all_smaller (D.card+2)).full (insert_of_sufficiency strict_insertion)
    first_insert le_rfl hp he

theorem delete_above (hu : Leading u D) (hp : positive (u ::ₘ D))
    (ht : polynomial (u ::ₘ D) t) (he : t < u.v) : polynomial D t := by
  have hd : positive D := delete_positive hu hp
  intro n A ha
  exact full_from_first hd ((show oneSigns.BelowPoint from below_point)
    hu.1 (positive_tests hp) (positive_tests hd) he (restrict_polynomial ht)) A ha

theorem delete_at (hu : Leading u D) (hp : positive (u ::ₘ D))
    (ht : polynomial (u ::ₘ D) u.v) : polynomial D (u.v+1) := by
  have he : portion u.γ u.v 1 + D = u ::ₘ D := by
    have hs : u = slot u.γ u.v := (slot_eq rfl).mpr (.inr rfl)
    simp [portion,← hs]
  apply full_from_first (delete_positive hu hp)
  have rem : oneSigns.RemovePortion := remove_portion
  have hh : auxiliary D (u.v + ↑(1:ℕ)) := @rem D u.γ u.v 1 hu.1
    (by rw [he]; exact positive_tests hp) (by rw [he]; exact restrict_polynomial ht)
  rw [Nat.cast_one] at hh
  intro n A ha
  exact hh A ha

theorem high_falling (hp : positive D) (ht : polynomial D t)
    (hb : AtMost (2*t) D) : Falling D t := by
  obtain ⟨A,ha⟩ := presentation D
  have hr : regularAbove D t := upper_regular (positive_tests hp) hb (restrict_polynomial ht)
  intro L R h hc s hs
  exact (regular_cut_iff (positive_tests hp) ha hb (s := s) (by omega)).mp
    (fun M hm ↦ hr _ ha M hm _ (by exact_mod_cast hs)) _ _ h hc

theorem reaches_top (hp : positive D) (ht : polynomial D t) (hb : AtMost b D)
    (hu : u ∈ D) (hx : t ≤ u.u)
    (hc : 2*t < b → ∃ v ∈ D, v.γ = b ∧ b-t < v.u) : Reach D t u.u := by
  by_cases h : 2*t < b
  · have he : tests D := positive_tests hp
    have ha : auxiliary D t := restrict_polynomial ht
    have h₁ := (show oneSigns.LowerCounts from lower_counts) hb he ha h
    have h₂ := SignPredicates.first_counts (S := oneSigns) faces equal_counts hb he
    apply long_block hb h (available h₁ h₂ h (hc h)) _ hu hx
    have reg : oneSigns.Poles := poles
    apply (@reg D b (b-t+1) he hb (by omega)).mp
    exact (show oneSigns.UpperBound from upper_bound) he hb ha h (by omega)
  · have h' : AtMost (2*t) D := fun _ hm ↦ (hb _ hm).trans (by omega)
    exact (high_falling hp ht h').reach h' hu hx

end Opposition
end Upq.Angular
