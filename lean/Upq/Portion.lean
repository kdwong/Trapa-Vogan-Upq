import Upq.Angular

/-! # Initial portions of an angular block -/

namespace Upq.Angular
open Multiset
variable {D E : Rows} {b c a : ℤ} {x : Row}

@[ext] theorem Row.ext {x y : Row} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x
  cases y
  congr

@[simp] theorem Row.dual_dual (x : Row) : x.dual.dual = x := by
  ext <;> simp [Row.dual]

@[simp] theorem Row.dual_γ (x : Row) : x.dual.γ = -x.γ := by
  simp [Row.γ,Row.dual,add_comm]

@[simp] theorem dual_cons (x : Row) (D : Rows) : dual (x ::ₘ D) = x.dual ::ₘ dual D :=
  Multiset.map_cons _ _ _

@[simp] theorem dual_dual (D : Rows) : dual (dual D) = D := by
  induction D using Multiset.induction_on with
  | empty => rfl
  | cons _ _ ih => simp [ih]

@[simp] theorem dual_card (D : Rows) : (dual D).card = D.card := Multiset.card_map _ _

theorem dual_mem : x.dual ∈ dual D ↔ x ∈ D := by
  have f : Function.Injective Row.dual := Function.LeftInverse.injective Row.dual_dual
  simp [dual, f.eq_iff]

@[simp] theorem dual_add (D E : Rows) : dual (D + E) = dual D + dual E :=
  Multiset.map_add _ _ _

@[simp] theorem pair_γ (a b : ℤ) : (pair a b).γ = a+b := max_add_min _ _
@[simp] theorem slot_γ (b a : ℤ) : (slot b a).γ = b := by simp [slot]

theorem slot_comm (b a : ℤ) : slot b (b-a) = slot b a := by
  ext <;> simp [slot,pair,max_comm,min_comm]

theorem slot_of_γ (h : x.γ = b) : slot b x.u = x := by
  have hv : b - x.u = x.v := by unfold Row.γ at h; omega
  ext <;> simp [slot,pair,hv,max_eq_left x.valid,min_eq_right x.valid]

theorem atMost_add : AtMost b (D+E) ↔ AtMost b D ∧ AtMost b E := by
  simp only [AtMost, mem_add, or_imp, forall_and]

theorem atMost_cons : AtMost b (x ::ₘ D) ↔ x.γ ≤ b ∧ AtMost b D := by
  simp [AtMost]

theorem AtMost.mono (hh : AtMost b E) (le : D ≤ E) : AtMost b D :=
  fun _ hx ↦ hh _ (mem_of_le le hx)

theorem portion_card (b a : ℤ) (g : ℕ) : (portion b a g).card = g := by
  induction g generalizing a with
  | zero => rfl
  | succ g ih => simp [portion, ih]

theorem portion_uniform (b a : ℤ) (g : ℕ) : Uniform b (portion b a g) := by
  induction g generalizing a with
  | zero => simp [Uniform,portion]
  | succ g ih =>
    intro x hx
    rw [portion, mem_cons] at hx
    rcases hx with rfl|hx
    · exact slot_γ b a
    · exact ih _ _ hx

theorem portion_split (b a : ℤ) (i j : ℕ) :
    portion b a (i+j) = portion b a i + portion b (a+i) j := by
  induction i generalizing a with
  | zero => simp [portion]
  | succ i ih =>
    rw [Nat.succ_add]
    simp only [portion,ih,cons_add]
    have : a+1+i = a+↑(i+1 : ℕ) := by omega
    rw [this]

theorem Chain.prepend {R R' : Rows} {g r : ℕ} (h : Chain R (a+g) R' r)
    (hb : AtMost b R) :
    Chain (portion b a g + R) a (portion (b+1) (a+1) g + R') r := by
  induction g generalizing a with
  | zero => simpa [portion] using h
  | succ g ih =>
    simp only [portion, cons_add]
    apply Chain.take
    · exact atMost_add.mpr ⟨fun x hx ↦ (portion_uniform b _ g x hx).le,hb⟩
    · apply ih
      rw [show a+1+g = a+↑(g+1 : ℕ) from by omega]
      exact h

end Upq.Angular
