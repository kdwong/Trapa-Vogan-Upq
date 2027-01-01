import Upq.Aq.LanglandsChamber

/-! # The real-root sign on a unitary Cartan -/

noncomputable section
open Equiv Finset
open scoped Classical
namespace Upq.RealCoroot
open Aq.Pf Aq.Pf.Isotropic Angular
variable {r h : ℕ}

/-- The fixed coordinates are compact. The remaining coordinates are
exchanged in pairs by the Cartan involution. -/
theorem root {x y : AllSlots r h} :
    (x ≠ y ∧ Chamber.theta x = y ∧ Chamber.theta y = x) ↔
      ∃ i, (x = pos i ∧ y = neg i) ∨ (x = neg i ∧ y = pos i) := by
  constructor
  · rintro ⟨hne,rfl,_⟩
    rcases x with (i|i)|i
    · exact ⟨i,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨i,Or.inr ⟨rfl,rfl⟩⟩
    exact (hne rfl).elim
  rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> exact ⟨by simp [pos,neg],rfl,rfl⟩

theorem pairing (γ : Weight r) (ν : Fin r → ℝ) (i : Fin r) (h : ℕ) :
    Chamber.coordinate γ ν (pos i : AllSlots r h) -
      Chamber.coordinate γ ν (neg i : AllSlots r h) = 2 * ν i :=
  Chamber.difference γ ν (pos i : AllSlots r h)

/-- An ordering of the distinct restrictions of the coordinate
characters to the compact torus. A paired coordinate occurs twice. -/
abbrev Order (r h : ℕ) := (Fin r ⊕ Fin h) ≃ Fin (r+h)

private def direction (a b : ℕ) : ℤ := if a < b then 1 else -1

/-- In (9.3e) a second plane contributes two complex root pairs,
an unpaired axis contributes one, and the real root contributes none. -/
def shift (u : Order r h) (i : Fin r) : ℤ :=
  2 * ∑ j ∈ univ.erase i, direction (u (.inl i)) (u (.inl j)) +
    ∑ j : Fin h, direction (u (.inl i)) (u (.inr j))

def value (m : ℤ) (u : Order r h) (i : Fin r) : ℂ :=
  (-1 : ℂ) ^ (m - shift u i)

theorem shift_even (u : Order r h) (i : Fin r) : Even (shift u i - (h : ℤ)) := by
  have hd (j : Fin h) : Even (direction (u (.inl i)) (u (.inr j)) - 1) := by
    unfold direction
    split <;> norm_num [Int.even_iff]
  have hs : Even (∑ j : Fin h, (direction (u (.inl i)) (u (.inr j)) - 1)) := by
    exact Finset.even_sum _ (fun j _ ↦ hd j)
  rw [sum_sub_distrib] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  unfold shift
  rw [add_sub_assoc]
  exact (even_two_mul _).add hs

theorem sign (m : ℤ) (u : Order r h) (i : Fin r) :
    value m u i = (-1 : ℂ) ^ (m - (h : ℤ)) := by
  unfold value
  rw [show m - shift u i = m - (h : ℤ) - (shift u i - h) by ring,
    zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0),(shift_even u i).neg_one_zpow,div_one]

/-- Evaluation of the shifted character at the element mα for a
real root with first endpoint x. An unpaired axis cannot occur. -/
def evalAt (γ : Weight r) (u : Order r h) : AllSlots r h → ℂ
  | .inl (.inl i) | .inl (.inr i) => value (γ i) u i
  | .inr _ => 1

/-- The real-root condition of Theorem 6.1(5). The values of the
differential on unpaired axes do not enter a real coroot pairing. -/
def Regular (γ : Weight r) (ν : Fin r → ℝ) (h : ℕ) : Prop :=
  ∀ x y : AllSlots r h, x ≠ y → Chamber.theta x = y → Chamber.theta y = x →
    Chamber.coordinate γ ν x = Chamber.coordinate γ ν y →
    ∀ u : Order r h, evalAt γ u x = 1

theorem regular_iff (γ : Weight r) (ν : Fin r → ℝ) (h : ℕ) :
    Regular γ ν h ↔ ∀ i, Odd (γ i - (h : ℤ)) → ν i ≠ 0 := by
  constructor
  · intro hv i ho hz
    have hd : Chamber.coordinate γ ν (pos i : AllSlots r h) =
        Chamber.coordinate γ ν (neg i : AllSlots r h) :=
      sub_eq_zero.mp (by rw [pairing,hz,mul_zero])
    have he := hv (pos i) (neg i) (by simp [pos,neg]) rfl rfl hd finSumFinEquiv
    rw [pos,evalAt,sign,ho.neg_one_zpow] at he
    norm_num at he
  intro hv x y hxy hx hy hi u
  have aux (i : Fin r) (he : Chamber.coordinate γ ν (pos i : AllSlots r h) =
      Chamber.coordinate γ ν (neg i : AllSlots r h)) : value (γ i) u i = 1 := by
    have hz : ν i = 0 := by
      have hh := pairing γ ν i h
      rw [he,sub_self] at hh
      linarith
    have he' := Int.not_odd_iff_even.mp (fun ho ↦ hv i ho hz)
    rw [sign,he'.neg_one_zpow]
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := root.mp ⟨hxy,hx,hy⟩
  · exact aux i hi
  exact aux i hi.symm

end Upq.RealCoroot
end
