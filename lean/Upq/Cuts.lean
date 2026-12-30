import Upq.Distance
import Upq.Forms

/-! # Sections 2 and 3. Partial sums and first signatures

The set S is allowed to be arbitrary whenever the argument only uses (2).
The relevant choices for a lift are initial segments in each compact row. -/

noncomputable section
open ClassicalFPP Finset
namespace Upq

variable {p q : ℕ}

def initial (p q k t : ℕ) : Finset (Index p q) :=
  univ.filter fun i ↦ Sum.elim (fun a : Fin p ↦ decide (a.val < k))
    (fun b : Fin q ↦ decide (b.val < t)) i

@[simp] theorem mem_initial_top {k t : ℕ} {i : Fin p} :
    Sum.inl i ∈ initial p q k t ↔ i.val < k := by simp [initial]

@[simp] theorem mem_initial_bottom {k t : ℕ} {j : Fin q} :
    Sum.inr j ∈ initial p q k t ↔ j.val < t := by simp [initial]

def sumOn (μ : UnitaryWeight p q) (S : Finset (Index p q)) : ℝ := ∑ i ∈ S, entry μ i

theorem sumOn_transfer (τ : UnitaryWeight p q) (i j : Index p q) (S : Finset (Index p q)) :
    sumOn (transfer τ i j) S = sumOn τ S + (if i ∈ S then 1 else 0) -
      (if j ∈ S then 1 else 0) := by
  simp [sumOn, sum_add_distrib, sum_sub_distrib]

theorem sumOn_transfer_le (τ : UnitaryWeight p q) (i j : Index p q) (S : Finset (Index p q)) :
    sumOn (transfer τ i j) S ≤ sumOn τ S + 1 := by
  rw [sumOn_transfer]
  split_ifs <;> linarith

/-- The coordinate order within either compact row. -/
def Precedes (a b : Index p q) : Prop :=
  match a, b with
  | .inl i, .inl j => i ≤ j
  | .inr i, .inr j => i ≤ j
  | _, _ => False

theorem entry_antitone (τ : Dominant p q) {a b : Index p q} (h : Precedes a b) :
    entry τ.val b ≤ entry τ.val a := by
  rcases a with i | i <;> rcases b with j | j
  · exact τ.property.1 h
  · exact False.elim h
  · exact False.elim h
  · exact τ.property.2.1 h

def singleChange (τ : UnitaryWeight p q) (i : Index p q) (r : ℤ) : UnitaryWeight p q :=
  let v := fun k ↦ entry τ k + (if k = i then (r : ℝ) else 0)
  ⟨fun k ↦ v (.inl k), fun k ↦ v (.inr k)⟩

theorem singleChange_entry (τ : UnitaryWeight p q) (i k : Index p q) (r : ℤ) :
    entry (singleChange τ i r) k = entry τ k + (if k = i then (r : ℝ) else 0) := by
  cases k <;> rfl

theorem singleChange_dominant (τ : Dominant p q) (i : Index p q) (r : ℤ)
    (h : ∀ a b, Precedes a b → entry τ.val b + (if b = i then (r : ℝ) else 0) ≤
      entry τ.val a + (if a = i then (r : ℝ) else 0)) :
    (singleChange τ.val i r).IsDominantIntegral := by
  have hint (k : Index p q) : ∃ m : ℤ, entry (singleChange τ.val i r) k = m := by
    obtain ⟨m, hm⟩ := entry_integral τ k
    refine ⟨m + if k = i then r else 0, ?_⟩
    rw [singleChange_entry, hm]
    split_ifs <;> simp
  exact ⟨fun a b hab ↦ h (.inl a) (.inl b) hab, fun a b hab ↦ h (.inr a) (.inr b) hab,
    fun a ↦ hint (.inl a), fun a ↦ hint (.inr a)⟩

/-- In a dominant transfer between distinct coordinates both intermediate
weights are dominant. This is the dominance issue in Lemma 2.1 and (22). -/
theorem separate_dominance (τ : Dominant p q) {i j : Index p q} (hne : i ≠ j)
    (h : (transfer τ.val j i).IsDominantIntegral) :
    (singleChange τ.val i (-1)).IsDominantIntegral ∧
    (singleChange τ.val j 1).IsDominantIntegral := by
  have hd (a b : Index p q) (hab : Precedes a b) :=
    entry_antitone (⟨_, h⟩ : Dominant p q) hab
  simp only [entry_transfer] at hd
  constructor
  · apply singleChange_dominant
    intro a b hab
    have h₀ := entry_antitone τ hab
    have h₁ := hd a b hab
    by_cases hai : a = i
    · have haj : a ≠ j := hai ▸ hne
      simp only [if_neg haj] at h₁
      simp only [Int.cast_neg, Int.cast_one]
      split_ifs at * <;> linarith
    · simp only [Int.cast_neg, Int.cast_one, if_neg hai]
      split <;> linarith
  · apply singleChange_dominant
    intro a b hab
    have h₀ := entry_antitone τ hab
    have h₁ := hd a b hab
    by_cases hbj : b = j
    · have hbi : b ≠ i := hbj ▸ hne.symm
      simp only [if_neg hbi] at h₁
      simp only [Int.cast_one]
      split_ifs at * <;> linarith
    · simp only [Int.cast_one, if_neg hbj]
      split <;> linarith

namespace Datum

variable (D : Datum)

/-- Inequality (2). -/
def Cut (S : Finset (Index D.p D.q)) : Prop :=
  ∀ μ : D.Weight, D.G.Occurs D.X μ → sumOn D.τ.val S ≤ sumOn μ.val S

theorem cut_empty : D.Cut ∅ := by
  intro μ _
  simp [sumOn]

theorem excluded_across_cut {S : Finset (Index D.p D.q)} (hc : D.Cut S)
    {i j : Index D.p D.q} (hi : i ∈ S) (hj : j ∉ S)
    (δ : D.Weight) (he : δ.val = transfer D.τ.val j i) :
    ¬ D.G.Occurs D.X δ := by
  intro h
  have hle := hc δ h
  rw [he, sumOn_transfer, if_pos hi, if_neg hj] at hle
  linarith

/-- At an occurring single transfer the prescribed first tests apply,
including the unchanged lowest type. -/
theorem nonnegative_transfer (ht : D.G.FirstTests D.X D.H D.τ) {μ : D.Weight}
    (ho : D.G.Occurs D.X μ) (i j : Index D.p D.q) (he : μ.val = transfer D.τ.val i j) :
    D.G.NonnegativeAt D.X D.H μ := by
  by_cases h : i = j
  · subst j
    rw [transfer_same] at he
    have hm : μ = D.τ := Subtype.ext he
    rw [hm]
    intro v hv
    by_cases hz : v = 0
    · simp [hz]
    exact (D.norm v hv hz).le
  · exact ht μ (D.first_of_transfer ho h he)

/-- A root transfer can repair a positive integral deficit across S only
if the deficit is one and the two indices lie on the prescribed sides. -/
theorem deficit_one {S : Finset (Index D.p D.q)} (hc : D.Cut S)
    {θ : D.Weight} (ho : D.G.Occurs D.X θ) {ζ : UnitaryWeight D.p D.q}
    {k l : Index D.p D.q} (he : θ.val = transfer ζ k l)
    (h : sumOn ζ S + 1 ≤ sumOn D.τ.val S) :
    sumOn D.τ.val S - sumOn ζ S = 1 ∧ k ∈ S ∧ l ∉ S := by
  have hle := hc θ ho
  rw [he, sumOn_transfer] at hle
  split_ifs at hle with hk hl hl
  · linarith
  · exact ⟨by linarith, hk, hl⟩
  · linarith
  · linarith

end Datum
end Upq
