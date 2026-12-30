import Upq.Aq.Restoration

/-! # The two separated exterior strings of (137)

The enlarged rank is N+2a. Infinitesimal coordinates of the original
module therefore increase by a in the integral coordinates used here. -/

namespace Upq.Aq

variable {a N : ℕ} {M : ℤ} {L : Multiset ℤ} {A B C J : Columns}

def raise (a : ℕ) (L : Multiset ℤ) := L.map (fun x : ℤ ↦ x + a)

def enlarged (N a : ℕ) (M : ℤ) (L : Multiset ℤ) :=
  string (M + (↑(N+a) : ℤ)) a + (raise a L + string (-M) a)

/-- At least one unused lattice point on either side of the middle. -/
def Gaps (N : ℕ) (M : ℤ) (L : Multiset ℤ) : Prop :=
  0 < M ∧ ∀ x ∈ L, -M < x ∧ x < M + N - 1

theorem gaps_exist (N : ℕ) (L : Multiset ℤ) :
    ∃ b : ℤ, ∀ M ≥ b, Gaps N M L := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨1,fun _ h ↦ ⟨h,by simp⟩⟩
  | @cons x L ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max b (|x| + 2),fun M h ↦ ?_⟩
    obtain ⟨hm,hl⟩ := hb M (le_trans (le_max_left _ _) h)
    refine ⟨hm,fun y hy ↦ ?_⟩
    rcases Multiset.mem_cons.mp hy with rfl|h'
    · have := le_abs_self y
      have := neg_le_abs y
      omega
    · exact hl y h'

theorem split_enlarged (hg : Gaps N M L) (hf : Fair J)
    (he : entries J = enlarged N a M L) :
    ∃ A B C : Columns, J = A ++ B ++ C ∧
      entries A = string (M + (↑(N+a) : ℤ)) a ∧
      entries B = raise a L ∧ entries C = string (-M) a := by
  obtain ⟨hm,hl⟩ := hg
  obtain ⟨I,U,hj,hi,hu⟩ := separate (t := M + (N : ℤ) + a - 1) hf he
    (fun x hx ↦ by have := (mem_string.mp hx).1; omega) (by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx|hx
      · obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
        have := hl y hy
        omega
      · have := (mem_string.mp hx).2
        omega)
  rw [hj] at hf
  obtain ⟨B,C,he,hb,hc⟩ := separate (t := -M + a) hf.append.2 hu (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    have := hl y hy
    omega) (fun _ hx ↦ (mem_string.mp hx).2)
  exact ⟨I,B,C,by rw [hj,he,List.append_assoc],hi,hb,hc⟩

theorem Column.entries_shift (c : Column) (d : ℤ) :
    (c.shift d).entries = c.entries.map (· + d) := by
  simp [Column.entries, Column.shift, Column.size, add_right_comm]

theorem entries_shift (J : Columns) (d : ℤ) :
    entries (shift d J) = (entries J).map (· + d) := by
  induction J <;> simp_all [shift, Column.entries_shift]

theorem shifted_back (h : entries B = raise a L) :
    entries (shift (-(a : ℤ)) B) = L := by
  rw [entries_shift,h,raise,Multiset.map_map]
  simp

structure Parts (N a : ℕ) (M : ℤ) (L : Multiset ℤ) (A B C : Columns) : Prop where
  left : entries A = string (M + (↑(N+a) : ℤ)) a
  mid : entries B = raise a L
  right : entries C = string (-M) a
  card : L.card = N

namespace Parts
variable (h : Parts N a M L A B C)
include h

theorem ranks : rank A = a ∧ rank B = N ∧ rank C = a := by
  simpa only [card_entries,card_string,raise,Multiset.card_map,h.card] using
    (show (entries A).card = (string (M + (↑(N+a) : ℤ)) a).card ∧
      (entries B).card = (raise a L).card ∧ (entries C).card = (string (-M) a).card from
      ⟨congrArg Multiset.card h.left,congrArg Multiset.card h.mid,congrArg Multiset.card h.right⟩)

theorem exterior_charges :
    charge A (rank (B ++ C)) = a * M ∧ charge C 0 = a * (-M) := by
  rw [rank_append,h.ranks.2.1,h.ranks.2.2]
  exact ⟨charge_string h.left,charge_string (by simpa using h.right)⟩

end Parts
end Upq.Aq
