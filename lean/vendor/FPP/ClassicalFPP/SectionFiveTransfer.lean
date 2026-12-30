import ClassicalFPP.SectionFiveContents
import Mathlib.Tactic.Ring

/-! The additional compact wall in the directional comparison of Lemma 5.1. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFive

/-- The unitary compact shift in Lemma 5.1 preserves the shifted sites. -/
theorem folded_sites {n : ℕ} (α : Weight n) (i : Fin n) :
    ((α i : ℝ) + n + 1) + ((n : ℝ) - 1 - 2 * i.val) = (site α i : ℝ) := by
  simp only [site, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (Nat.le_of_lt i.isLt)]
  ring

theorem common_determinant_shift (p q : ℕ) :
    ((p : ℤ) + 1) + q = (p : ℤ) + q + 1 ∧
      ((q : ℤ) + 1) + p = (p : ℤ) + q + 1 := by omega

/-- A dominant unitary lowering above content one satisfies the additional
nonnegativity wall for `Sp(p+1)`. Interchanging the rows gives the other
direction. Compact tensor occurrence and the signature comparison are
separate representation-theoretic assertions. -/
theorem lowering_nonnegative_above_one {p q : ℕ} {α : Weight (p + 1)} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (i : Fin (p + 1))
    (hshift : Antitone (fun j ↦ (α j : ℤ) - if j = i then 1 else 0))
    (hc : 1 < content (sites α β) (site α i)) :
    ∀ j, 0 ≤ (α j : ℤ) - if j = i then 1 else 0 := by
  have hi : 1 ≤ α i := by
    by_contra hn
    have hz : α i = 0 := by omega
    have he : i = Fin.last p := by
      by_contra hne
      have h := hshift (Fin.le_last i)
      simp only [hz, ite_true, if_neg (show Fin.last p ≠ i from fun h ↦ hne h.symm), sub_zero] at h
      omega
    subst i
    have ht := terminal_content hα hβ hz
    have hs : site α (Fin.last p) = 2 := by simp [site, hz]
    rw [hs, ht] at hc
    split_ifs at hc <;> norm_num at hc
  intro j
  split_ifs with h
  · subst j; omega
  · exact Nat.cast_nonneg _

/-- The same nonnegativity wall holds when the lowering is in the second
compact symplectic factor. -/
theorem second_lowering_nonnegative_above_one {p q : ℕ}
    {α : Weight p} {β : Weight (q + 1)}
    (hα : Antitone α) (hβ : Antitone β) (i : Fin (q + 1))
    (hshift : Antitone (fun j ↦ (β j : ℤ) - if j = i then 1 else 0))
    (hc : 1 < content (sites α β) (site β i)) :
    ∀ j, 0 ≤ (β j : ℤ) - if j = i then 1 else 0 := by
  have hc' : 1 < content (sites β α) (site β i) := by
    simpa only [sites, add_comm] using hc
  exact lowering_nonnegative_above_one hβ hα i hshift hc'

end ClassicalFPP.SectionFive
