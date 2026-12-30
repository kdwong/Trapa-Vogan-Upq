import Upq.Aq.Restoration

/-! # Ordered partitions of a regular compact character -/

namespace Upq.Aq
open Multiset
variable {u : ℤ} {a b : ℕ} {J : Columns} {c : Column}

theorem string_nodup (u : ℤ) (a : ℕ) : (string u a).Nodup :=
  (Multiset.nodup_range a).map (f := fun i : ℕ ↦ u + i) (fun _ _ he ↦ Nat.cast_injective (R := ℤ) (add_left_cancel he))

theorem string_add (u : ℤ) (a b : ℕ) :
    string u (a+b) = string u a + string (u+a) b := by
  simp only [string,range_add,map_add,map_map,Function.comp_def,Nat.cast_add,add_assoc]

theorem string_split (u : ℤ) (a b : ℕ) :
    string u (a+b) = string (u+b) a + string u b := by
  rw [Nat.add_comm,string_add,add_comm]

theorem disjoint_order {c d : Column} (h : d.center ≤ c.center)
    (hd : ∀ i ∈ c.entries, i ∉ d.entries) : d.high < c.low := by
  have hc := c.le_high
  have he := d.le_high
  unfold Column.center at h
  by_contra! hb
  have h' : d.low ≤ c.high := by omega
  exact hd (max d.low c.low) (Column.mem_entries.mpr (by omega))
    (Column.mem_entries.mpr (by omega))

theorem split_regular (hf : Fair (c :: J)) (he : entries (c :: J) = string u a) :
    c.low = u + rank J ∧ entries J = string u (rank J) := by
  have hn := (string_nodup u a)
  rw [← he,entries_cons,Multiset.nodup_add] at hn
  have hl (i) (hi : i ∈ entries J) : i < c.low := by
    have hmem : ∃ d ∈ J, i ∈ d.entries := by
      clear hn hf he
      induction J with
      | nil => simp at hi
      | cons d J ih =>
        rcases Multiset.mem_add.mp hi with h|h
        · exact ⟨d,by simp,h⟩
        · obtain ⟨z,hz,hi⟩ := ih h
          exact ⟨z,List.mem_cons_of_mem _ hz,hi⟩
    obtain ⟨d,hd,h⟩ := hmem
    refine (Column.mem_entries.mp h).2.trans_lt (disjoint_order
      ((List.pairwise_cons.mp hf).1 d hd) ?_)
    intro z hzc hzd
    exact Multiset.disjoint_left.mp hn.2.2 hzc (subset_entries hd hzd)
  have ha : a = c.size + rank J := by
    simpa only [card_entries,card_string,rank_cons] using congrArg Multiset.card he.symm
  have ha' := c.pos
  have hb : c.high ∈ entries (c :: J) :=
    Multiset.mem_add.mpr (.inl (Column.mem_entries.mpr ⟨c.le_high,le_rfl⟩))
  have hx : u + a - 1 ∈ entries (c :: J) := by
    rw [he,mem_string]
    unfold Column.size at ha
    omega
  rw [he,mem_string] at hb
  have h : c.low = u + rank J := by
    rcases Multiset.mem_add.mp hx with h|h
    · have := (Column.mem_entries.mp h).2
      unfold Column.high at *
      omega
    · have := hl _ h
      have := c.le_high
      omega
  refine ⟨h,?_⟩
  rw [entries_cons,ha,string_split,← h] at he
  exact add_left_cancel he

theorem compact_exponents (hf : Fair J) (he : entries J = string u a) :
    ∀ i, exponent J i = u := by
  induction J generalizing a with
  | nil => exact fun i ↦ Fin.elim0 i
  | cons c J ih =>
    obtain ⟨hc,hj⟩ := split_regular hf he
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [exponent] using sub_eq_of_eq_add hc
    · exact ih (List.pairwise_cons.mp hf).2 hj j

end Upq.Aq
