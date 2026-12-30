import SharedGK.Modules.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! The ordered real inequalities in Lemmas 3.3--3.5.
The representation-theoretic transfer hypotheses are not asserted here. -/

namespace ClassicalFPP.SectionThree

/-- A step of length at most one cannot cross either forbidden interval
of width greater than one. -/
theorem spectral_component_preserved {ℓ h x y : ℝ} (hℓ : 0 ≤ ℓ) (hgap : 1 < h - ℓ)
    (hy : y ≤ -h ∨ (-ℓ ≤ y ∧ y ≤ ℓ) ∨ h ≤ y) (hstep : |y - x| ≤ 1) :
    (x ≤ -h → y ≤ -h) ∧
      ((-ℓ ≤ x ∧ x ≤ ℓ) → -ℓ ≤ y ∧ y ≤ ℓ) ∧ (h ≤ x → h ≤ y) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hstep
  constructor
  · intro hx
    rcases hy with hy | ⟨hyl, hyu⟩ | hy
    · exact hy
    · linarith
    · linarith
  constructor
  · rintro ⟨hxl, hxu⟩
    rcases hy with hy | ⟨hyl, hyu⟩ | hy
    · exfalso; linarith
    · exact ⟨hyl, hyu⟩
    · exfalso; linarith
  · intro hx
    rcases hy with hy | ⟨hyl, hyu⟩ | hy
    · linarith
    · linarith
    · exact hy

/-- The numerical separation used in the first assertion of Lemma 3.3.
A positive coordinate excludes the entirely negative spectral component. -/
theorem signed_spectral_separation {n : ℕ} (s : Fin (n + 1) → ℝ) {ℓ h : ℝ}
    (hℓ : 0 ≤ ℓ) (hgap : 1 < h - ℓ)
    (hallowed : ∀ i, s i ≤ -h ∨ (-ℓ ≤ s i ∧ s i ≤ ℓ) ∨ h ≤ s i)
    (hstep : ∀ i : Fin n, |s i.succ - s i.castSucc| ≤ 1)
    (hpositive : ∃ i, 0 < s i) :
    (∀ i, h ≤ s i) ∨ ∀ i, |s i| ≤ ℓ := by
  have propagate (Q : ℝ → Prop)
      (hQ : ∀ i : Fin n, Q (s i.castSucc) → Q (s i.succ))
      (hzero : Q (s 0)) : ∀ i, Q (s i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact hzero
    | succ i hi => exact hQ i hi
  rcases hallowed 0 with hzero | hzero | hzero
  · have hall : ∀ i, s i ≤ -h := propagate (fun x ↦ x ≤ -h)
      (fun i ↦ (spectral_component_preserved hℓ hgap (hallowed i.succ) (hstep i)).1) hzero
    obtain ⟨i, hi⟩ := hpositive
    have := hall i
    exfalso; linarith
  · right
    have hall := propagate (fun x ↦ -ℓ ≤ x ∧ x ≤ ℓ)
      (fun i ↦ (spectral_component_preserved hℓ hgap (hallowed i.succ) (hstep i)).2.1) hzero
    exact fun i ↦ abs_le.mpr (hall i)
  · exact Or.inl (propagate (fun x ↦ h ≤ x)
      (fun i ↦ (spectral_component_preserved hℓ hgap (hallowed i.succ) (hstep i)).2.2) hzero)

/-- A content chain beginning at zero cannot cross an omitted interval
of width greater than one. -/
theorem zero_chain_contents_le {n : ℕ} (c : Fin (n + 1) → ℝ) {ℓ h : ℝ}
    (hℓ : 0 ≤ ℓ) (hgap : 1 < h - ℓ) (hzero : c 0 = 0)
    (hallowed : ∀ i, c i ≤ ℓ ∨ h ≤ c i)
    (hstep : ∀ i : Fin n, c i.succ - c i.castSucc ≤ 1) :
    ∀ i, c i ≤ ℓ := by
  intro i
  induction i using Fin.induction with
  | zero => simpa only [hzero] using hℓ
  | succ i hi =>
    rcases hallowed i.succ with hs | hs
    · exact hs
    · have := hstep i
      linarith

/-- Once the upper endpoint of a positive block is at most ℓ, both signed
coordinates have absolute value at most ℓ. -/
theorem positive_block_absolute_bound {γ x ℓ : ℝ}
    (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hupper : γ + x ≤ ℓ) :
    |γ + x| ≤ ℓ ∧ |γ - x| ≤ ℓ := by
  constructor
  · rwa [abs_of_nonneg (add_nonneg hγ hx)]
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The off-Levi estimates in Lemma 3.4. -/
theorem separated_pairing_bounds {ι : Type*} (lam : ι → ℝ) (I : Set ι) {ℓ h : ℝ}
    (hh : 0 < h) (hlh : ℓ < h)
    (hhigh : ∀ i ∈ I, h ≤ lam i) (hlow : ∀ j ∉ I, |lam j| ≤ ℓ) :
    (∀ i ∈ I, ∀ j ∉ I, h - ℓ ≤ lam i - lam j ∧ h - ℓ ≤ lam i + lam j) ∧
    (∀ i ∈ I, ∀ j ∈ I, 2 * h ≤ lam i + lam j) ∧
    (∀ i ∈ I, 0 < 2 * lam i) ∧ (∀ i ∈ I, 0 < lam i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    have hi' := hhigh i hi
    obtain ⟨hjl, hju⟩ := abs_le.mp (hlow j hj)
    constructor <;> linarith
  · intro i hi j hj
    have := hhigh i hi
    have := hhigh j hj
    linarith
  · intro i hi
    have := hhigh i hi
    linarith
  · intro i hi
    exact hh.trans_le (hhigh i hi)

/-- If no coordinate is zero, an opposite-sign pair whose sum of absolute
values exceeds one cannot be joined by a step of length at most one. -/
theorem sign_preserved_by_unit_step {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hterminal : 1 < |x| + |y|) (hstep : |y - x| ≤ 1) :
    (0 < x ↔ 0 < y) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hstep
  constructor
  · intro hxp
    by_contra hyp
    have hyn : y < 0 := lt_of_le_of_ne (le_of_not_gt hyp) hy
    rw [abs_of_pos hxp, abs_of_neg hyn] at hterminal
    linarith
  · intro hyp
    by_contra hxp
    have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx
    rw [abs_of_neg hxn, abs_of_pos hyp] at hterminal
    linarith

/-- The sign-separation step of Lemma 3.5. The terminal lower bound is
required on distinct coordinates, as in type D. -/
theorem terminal_chain_positive {n : ℕ} (s : Fin (n + 1) → ℝ)
    (hnonzero : ∀ i, s i ≠ 0)
    (hterminal : ∀ i j, i ≠ j → 1 < |s i| + |s j|)
    (hstep : ∀ i : Fin n, |s i.succ - s i.castSucc| ≤ 1)
    (hpositive : ∃ i, 0 < s i) : ∀ i, 0 < s i := by
  have hsign : ∀ i, (0 < s i ↔ 0 < s 0) := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi =>
      have hne : i.castSucc ≠ i.succ := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at this
        omega
      exact (sign_preserved_by_unit_step (hnonzero i.castSucc) (hnonzero i.succ)
        (hterminal i.castSucc i.succ hne) (hstep i)).symm.trans hi
  obtain ⟨j, hj⟩ := hpositive
  exact fun i ↦ (hsign i).mpr ((hsign j).mp hj)

end ClassicalFPP.SectionThree
