import Upq.Aq.ExteriorProduct
import Upq.Aq.Degrees
import Upq.Aq.LeviReductive

/-! # Counting both compact rows by a single assignment of slots -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q r s : ℕ} {A B I J U V : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}

namespace Nest
open Finset Rows

abbrev Slots (p q : ℕ) := Fin (p+q)
abbrev Assignment (J : Columns) (p q : ℕ) := Slots p q → Fin J.length

def entry (b : Bool) (c : Column) := if b then c.r else c.s

def selected (g : Assignment J p q) (k : Fin J.length) (b : Bool) :=
  univ.filter fun i ↦ (i.val < p ↔ b = true) ∧ g i = k

theorem select_upper (g : Assignment J p q) (k : Fin J.length) :
    (selected g k true).card = (univ.filter fun i : Fin p ↦ g (first q i) = k).card := by
  rw [selected,← Nat.cast_id ((univ.filter _).card),← sum_boole,
    ← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  simp [first]
  congr! 2

theorem select_lower (g : Assignment J p q) (k : Fin J.length) :
    (selected g k false).card = (univ.filter fun i : Fin q ↦ g (second p i) = k).card := by
  rw [selected,← Nat.cast_id ((univ.filter _).card),← sum_boole,
    ← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  simp [second]
  congr! 2

def Counts (g : Assignment J p q) : Prop :=
  ∀ k b, (selected g k b).card = entry b J[k]

theorem counts (d : Layout J p q) : Counts (J := J) d.block := by
  intro k b
  cases b with
  | false =>
    rw [select_lower]
    simp only [Layout.block,second,Equiv.symm_apply_apply,Sum.elim_inr]
    exact d.bot_count k
  | true =>
    rw [select_upper]
    simp only [Layout.block,first,Equiv.symm_apply_apply,Sum.elim_inl]
    exact d.top_count k

def Counts.layout {g : Assignment J p q} (h : Counts g) : Layout J p q where
  top i := g (first q i)
  bot i := g (second p i)
  top_count k := (select_upper g k).symm.trans (h k true)
  bot_count k := (select_lower g k).symm.trans (h k false)

theorem Counts.layout_eq {g : Assignment J p q} (h : Counts g) : h.layout.block = g := by
  funext i
  apply by_rows i <;> intro a <;> simp [Layout.block,layout,first,second]

/-! ## The number of slots in a distinguished block -/

theorem counted {n : ℕ} (f : Fin n → Fin J.length) :
    (∑ k, (univ.filter fun i ↦ f i = k).card) = n :=
  Blocks.size_sum f _ (fun _ ↦ rfl)

theorem total (g : Assignment J p q) (b : Bool) (hs : Signature J p q) :
    (∑ k, (selected g k b).card) = ∑ k : Fin J.length, entry b J[k] := by
  rw [Layout.column_sum]
  cases b with
  | false =>
    simp only [select_lower]
    exact (counted _).trans hs.2.symm
  | true =>
    simp only [select_upper]
    exact (counted _).trans hs.1.symm

theorem counts_of_others {g : Assignment J p q} (hs : Signature J p q) (a : Fin J.length)
    (h : ∀ k, k ≠ a → ∀ b, (selected g k b).card = entry b J[k]) :
    Counts g := by
  intro k b
  by_cases he : k = a
  · subst k
    have hh := total g b hs
    rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase univ (fun k ↦ entry b J[k])
      (mem_univ a)] at hh
    exact add_right_cancel ((congrArg ((selected g a b).card + ·)
      (sum_congr (s₁ := univ.erase a) rfl fun k hk ↦ h k (mem_erase.mp hk).1 b)).symm.trans hh)
  exact h k he b

end Nest

/-! ## The two subdivisions and the distinguished block -/

def outside (m n : ℕ) (ha : 0 < m+n) (u : ℤ) : Column := ⟨m,n,u,ha⟩

namespace Nest
open Finset Rows


theorem within_exists (d : Layout J r s) (k : Fin J.length) (hp : J[k].r = p)
    (hq : J[k].s = q) : Nonempty (Within d k p q) := by
  subst p q
  exact factors d k

structure Segment (p q : ℕ) where
  pre : Columns
  seq : Columns
  post : Columns
  signature : Signature seq p q
  pos : 0 < p+q

namespace Segment
variable (T : Segment p q)

def block := outside p q T.pos (rank T.post)
def coarse := T.pre ++ [T.block] ++ T.post
def fine := T.pre ++ T.seq ++ T.post
def inner := shift (-(rank T.post:ℤ)) T.seq

theorem inner_sig : Signature T.inner p q := T.signature.shift _

theorem coarse_sig (hu : upper T.pre + p + upper T.post = r)
    (hl : lower T.pre + q + lower T.post = s) : Signature T.coarse r s := by
  simp only [Signature,coarse,upper_append,lower_append,upper_cons,lower_cons,
    upper_nil,lower_nil,add_zero,block,outside,hu,hl,and_self]

theorem segment_degree :
    degree T.fine = degree T.coarse + degree T.inner := by
  rw [inner,degree_shift]
  exact degree_refine T.block T.signature T.pre T.post

def mid : Fin T.coarse.length := ⟨T.pre.length,by simp [coarse]⟩

theorem mid_eq : T.coarse[T.mid] = T.block := by
  change (T.pre ++ [T.block] ++ T.post)[T.pre.length] = _
  rw [List.getElem_append_left (by simp),List.getElem_append_right le_rfl]
  simp

theorem mid_exp : exponent T.coarse T.mid = 0 := by
  have he : T.coarse.drop (T.mid.val+1) = T.post := by
    change (T.pre ++ [T.block] ++ T.post).drop (T.pre.length+1) = _
    rw [show T.pre.length + 1 = (T.pre ++ [T.block]).length from by simp,
      List.drop_left]
  rw [exponent,mid_eq,he]
  exact sub_self _

theorem has_middle (d : Layout T.coarse r s) :
    Nonempty (Within d T.mid p q) := by
  apply within_exists <;> rw [T.mid_eq] <;> rfl

theorem nonempty : 0 < T.seq.length := by
  have h := T.signature.rank_eq
  have := T.pos
  by_contra! he
  rw [List.eq_nil_of_length_eq_zero (by omega : T.seq.length = 0),rank_nil] at h
  omega

end Segment
end Nest

end Upq.Aq

end
