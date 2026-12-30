import ClassicalFPP.SectionSixContentMultiplicity
import Upq.Presentations
import Upq.Portion

/-! # Matching occurrences of repeated rows with labelled positions -/

noncomputable section
open Finset Equiv
namespace Upq.Angular
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}

theorem collected_rows (f : I → Row) :
    (∑ i, ({f i} : Rows)) = univ.val.map f := by
  have he := Multiset.sum_map_singleton (univ.val.map f)
  rw [Multiset.map_map] at he
  exact he

/-- Equal multisets give a matching of the labelled occurrences, with repetitions. -/
theorem match_entries {A : Type} {f : I → A} {g : J → A} (h : univ.val.map f = univ.val.map g) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  apply ClassicalFPP.SectionSix.equiv_of_equal_sums
  intro a
  have e := congrArg (fun t : Multiset A ↦ (t.map a).sum) h
  simp only [Multiset.map_map] at e
  exact e

theorem match_rows {f : I → Row} {g : J → Row} (h : univ.val.map f = univ.val.map g) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i :=
  match_entries h

end Upq.Angular
