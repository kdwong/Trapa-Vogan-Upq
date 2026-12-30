import Upq.ExtremeConfiguration
import Upq.Portion

/-! # Endpoint counts at strict angular cuts (Sections 7 and 18) -/

namespace Upq.Angular
open Multiset

def occurrences (L : Rows) (s : ℤ) : ℕ := (L.map Row.u).count s + (L.map Row.v).count s

def Falling (D : Rows) (t : ℤ) : Prop :=
  ∀ L R : Rows, D = L + R → Cut L R →
    ∀ s : ℤ, t < s → occurrences L s ≤ occurrences L (s-1)

variable {D L R E K : Rows} {b a s t : ℤ} {x : Row} {g : ℕ}

theorem occurrences_add (D E : Rows) (s : ℤ) :
    occurrences (D+E) s = occurrences D s + occurrences E s := by
  simp only [occurrences,map_add,count_add]
  omega

theorem occurrences_zero (h : ∀ x ∈ D, x.u < t) (hs : t ≤ s) :
    occurrences D s = 0 := by
  have hu : s ∉ D.map Row.u := by
    rintro he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    exact (h x hx).not_ge hs
  have hv : s ∉ D.map Row.v := by
    rintro he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    exact (h x hx).not_ge (hs.trans x.valid)
  simp [occurrences,hu,hv]

theorem Cut.add_left (h : Cut L R) (h' : Cut E R) : Cut (L+E) R := by
  intro x hx
  rcases mem_add.mp hx with hx|hx
  · exact h x hx
  · exact h' x hx

theorem Cut.add_right (h : Cut L R) (h' : Cut L E) : Cut L (R+E) := by
  intro x hx y hy
  rcases mem_add.mp hy with hy|hy
  · exact h x hx y hy
  · exact h' x hx y hy

theorem Uniform.cut (h : Uniform b L) (hl : Below b R) : Cut L R := by
  intro x hx y hy
  exact (hl y hy).trans_eq (h x hx).symm

theorem Falling.tail (h : Falling (L+R) t) (hc : Cut L R)
    (hl : ∀ x ∈ L, x.u < t) : Falling R t := by
  rintro E K rfl he s hs
  have hc' : Cut L K := fun x hx y hy ↦ hc x hx y (mem_add.mpr (.inr hy))
  have hf := h (L+E) K (add_assoc _ _ _).symm (hc'.add_left he) s hs
  rw [occurrences_add,occurrences_add,occurrences_zero hl hs.le,
    occurrences_zero hl (show t ≤ s-1 by omega),zero_add,zero_add] at hf
  exact hf

theorem portion_upper (b a : ℤ) (g : ℕ) (x : Row) (hx : x ∈ portion b a g) :
    x.u < a+g ∨ x.u ≤ b-a := by
  induction g generalizing a with
  | zero => simp [portion] at hx
  | succ g ih =>
    rw [portion,mem_cons] at hx
    rcases hx with rfl|hx
    · simp only [slot,pair]
      omega
    · have := ih _ hx
      omega

theorem Selection.upper (sel : Selection D a b g R) :
    ∀ x ∈ D, x.γ = b → x.u < a+g := by
  intro x hx hγ
  rw [sel.decomp,mem_add] at hx
  rcases hx with hx|hx
  · have := sel.length
    have := portion_upper b a g x hx
    omega
  · exact sel.stop x hx hγ

theorem first_block (hb : AtMost b D) :
    ∃ L R, D = L+R ∧ Uniform b L ∧ Below b R := by
  refine ⟨D.filter (fun x ↦ x.γ = b),D.filter (fun x ↦ ¬x.γ = b),
    (filter_add_not _ _).symm,fun x hx ↦ (mem_filter.mp hx).2,?_⟩
  intro x hx
  exact lt_of_le_of_ne (hb _ (mem_filter.mp hx).1) (mem_filter.mp hx).2

end Upq.Angular
