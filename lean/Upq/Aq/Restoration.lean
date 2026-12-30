import Upq.Aq.Separate

/-! # Central weights of consecutive factors

`charge A d` is the sum of the inducing exponents in A, counted with
their block sizes, when d coordinates follow A. -/

namespace Upq.Aq
open Multiset

def charge : Columns → ℕ → ℤ
  | [], _ => 0
  | c :: J, d => (c.size : ℤ) * (c.low - (rank J + d)) + charge J d

def string (u : ℤ) (m : ℕ) : Multiset ℤ :=
  (Multiset.range m).map fun i : ℕ ↦ u + i

@[simp] theorem card_string (u : ℤ) (m : ℕ) : (string u m).card = m := by simp [string]

theorem mem_string {u x : ℤ} {m : ℕ} :
    x ∈ string u m ↔ u ≤ x ∧ x < u + m := by
  simp only [string, Multiset.mem_map, Multiset.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩
    omega
  · rintro ⟨ha,hb⟩
    exact ⟨(x-u).toNat, by omega, by omega⟩

theorem sum_string (u : ℤ) (m : ℕ) :
    2 * (string u m).sum = (m : ℤ) * (2*u + m - 1) := by
  induction m with
  | zero => simp [string]
  | succ m ih =>
    have h : string u (m+1) = (u+m) ::ₘ string u m := by
      simp [string, Multiset.range_succ]
    rw [h,sum_cons,mul_add,ih]
    push_cast
    ring

theorem charge_eq (J : Columns) (d : ℕ) :
    2 * charge J d = 2 * (entries J).sum - (rank J : ℤ) * (rank J - 1 + 2*d) := by
  induction J with
  | nil => simp [charge]
  | cons c J ih =>
    have hs : c.entries = string c.low c.size := rfl
    rw [charge,entries_cons,hs,Multiset.sum_add,rank_cons,mul_add,ih,
      mul_add 2 (string c.low c.size).sum,sum_string]
    push_cast
    ring

theorem charge_string {J : Columns} {m d : ℕ} {x : ℤ}
    (he : entries J = string (x + d) m) : charge J d = m * x := by
  have hr := congrArg Multiset.card he
  rw [card_entries,card_string] at hr
  have h := charge_eq J d
  rw [he,hr,sum_string] at h
  linarith

theorem exponent_middle (A B C : Columns) (i : ℕ) (hi : i < B.length) :
    ∃ j : Fin (A ++ B ++ C).length, j.val = A.length + i ∧
    exponent (A ++ B ++ C) j =
      exponent (shift (-(rank C : ℤ)) B) ⟨i, by simpa [shift] using hi⟩ := by
  have hj : A.length + i < (A ++ B ++ C).length := by simp; omega
  refine ⟨⟨_,hj⟩,rfl,?_⟩
  unfold exponent
  have h : ((A ++ B) ++ C).drop (A.length + i + 1) = B.drop (i + 1) ++ C := by
    simp [add_assoc, List.drop_append_of_le_length, show i+1 ≤ B.length by omega]
  have h' : (shift (-(rank C : ℤ)) B).drop (i + 1) = shift (-(rank C : ℤ)) (B.drop (i+1)) := by
    simp only [shift,List.map_drop]
  rw [h,h',rank_append,rank_shift]
  simp [hi,shift,Column.shift]
  omega

end Upq.Aq
