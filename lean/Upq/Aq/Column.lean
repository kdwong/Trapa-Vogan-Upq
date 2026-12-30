import Upq.Angular
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Ring

/-! # Ordered strings and determinant exponents

At total rank N, the coordinate k denotes the number k + (1-N)/2.
The bottom of a string is the ordinary determinant exponent plus the
total rank to its right. Repeated coordinates retain their multiplicity. -/

namespace Upq.Aq

structure Column where
  r : ℕ
  s : ℕ
  low : ℤ
  pos : 0 < r+s
  deriving DecidableEq

abbrev Columns := List Column

namespace Column

def size (c : Column) := c.r + c.s
def high (c : Column) := c.low + c.size - 1
def center (c : Column) := c.low + c.high
def entries (c : Column) : Multiset ℤ :=
  (Multiset.range c.size).map fun i : ℕ ↦ c.low + i

def shift (a : ℤ) (c : Column) : Column := { c with low := c.low + a }

theorem le_high (c : Column) : c.low ≤ c.high := by
  have := c.pos
  simp only [high, size]
  omega

theorem mem_entries {c : Column} {i : ℤ} : i ∈ c.entries ↔ c.low ≤ i ∧ i ≤ c.high := by
  simp only [entries, Multiset.mem_map, Multiset.mem_range, high]
  constructor
  · rintro ⟨k,hk,rfl⟩
    omega
  · rintro ⟨ha,hb⟩
    exact ⟨(i - c.low).toNat, by omega, by omega⟩

@[simp] theorem card_entries (c : Column) : c.entries.card = c.size := by simp [entries]

end Column

def upper (J : Columns) : ℕ := (J.map Column.r).sum
def lower (J : Columns) : ℕ := (J.map Column.s).sum
def rank (J : Columns) : ℕ := (J.map Column.size).sum
def entries : Columns → Multiset ℤ
  | [] => 0
  | c :: J => c.entries + entries J
def shift (a : ℤ) (J : Columns) := J.map (Column.shift a)

def Signature (J : Columns) (p q : ℕ) : Prop := upper J = p ∧ lower J = q

/-- Twice the restored center differs from `Column.center` by 1-N. -/
def Fair (J : Columns) : Prop := J.Pairwise fun i j ↦ j.center ≤ i.center

/-- Trapa's mediocre range, in the normalization of (114). -/
def Admissible (J : Columns) : Prop :=
  J.Pairwise fun i j ↦ -|(i.size : ℤ) - j.size| ≤ i.center - j.center

def exponent (J : Columns) (i : Fin J.length) : ℤ :=
  J[i].low - rank (J.drop (i.val + 1))

theorem Fair.admissible {J : Columns} (h : Fair J) : Admissible J :=
  List.Pairwise.imp (fun {_ _} h ↦ (neg_nonpos.mpr (abs_nonneg _)).trans (sub_nonneg.mpr h)) h

@[simp] theorem rank_nil : rank [] = 0 := rfl
@[simp] theorem rank_cons (c : Column) (J : Columns) : rank (c :: J) = c.size + rank J := by
  simp [rank]

@[simp] theorem rank_append (I J : Columns) : rank (I ++ J) = rank I + rank J := by
  simp [rank]

theorem rank_eq (J : Columns) : rank J = upper J + lower J := by
  induction J with
  | nil => rfl
  | cons c J ih =>
    rw [rank_cons, ih]
    simp only [upper, lower, Column.size, List.map_cons, List.sum_cons]
    omega

@[simp] theorem entries_nil : entries [] = 0 := rfl
@[simp] theorem entries_cons (c : Column) (J : Columns) :
    entries (c :: J) = c.entries + entries J := by simp [entries]
@[simp] theorem entries_append (I J : Columns) :
    entries (I ++ J) = entries I + entries J := by
  induction I <;> simp_all [add_assoc]
@[simp] theorem card_entries (J : Columns) : (entries J).card = rank J := by
  induction J <;> simp_all

theorem rank_at (J : Columns) (i : Fin J.length) :
    rank J = rank (J.take i.val) + J[i].size + rank (J.drop (i.val + 1)) := by
  have h := List.take_append_drop (i.val + 1) J
  rw [List.take_succ_eq_append_getElem i.isLt] at h
  have e := congrArg rank h.symm
  rw [rank_append, rank_append, rank_cons, rank_nil, add_zero] at e
  exact e

/-- Equation (113) multiplied by two. -/
theorem restored_center (J : Columns) (i : Fin J.length) :
    J[i].center + 1 - rank J = 2 * exponent J i +
      rank (J.drop (i.val + 1)) - rank (J.take i.val) := by
  have := rank_at J i
  simp only [exponent, Column.center, Column.high]
  omega

end Upq.Aq
