import ClassicalFPP.UnitaryBlockData
import Mathlib.Order.Fin.Basic

/-! The row difference formula shared by §§3 and 4. -/

noncomputable section
open scoped Classical BigOperators

namespace ClassicalFPP.UnitaryRows

def orderedSkewSum {N : ℕ} (a : Fin N → ℝ) (k : Fin N) : ℝ :=
  (∑ j : Fin N, if j < k then a j else 0) -
    ∑ j : Fin N, if k < j then a j else 0

theorem orderedSkewSum_step {N : ℕ} (a : Fin N → ℝ)
    {i j : Fin N} (adj : i.val + 1 = j.val) :
    orderedSkewSum a j - orderedSkewSum a i = a i + a j := by
  have eq (k : Fin N) :
      (if k < j then a k else 0) - (if j < k then a k else 0) -
        ((if k < i then a k else 0) - (if i < k then a k else 0)) =
      (if i = k then a k else 0) + (if j = k then a k else 0) := by
    split_ifs <;> first | omega | ring
  simpa only [orderedSkewSum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ ↦ eq k)

def blockRowSize (top : Bool) (b : UnitaryBlock) : ℕ :=
  if top then b.topSize else b.bottomSize

def blockRowImbalance (top : Bool) (b : UnitaryBlock) : ℝ :=
  ((blockRowSize (!top) b : ℝ) - blockRowSize top b) / 2

def blockRowOrientation (top : Bool) (b : UnitaryBlock) : ℝ :=
  if top then b.orientationOffset else -b.orientationOffset

theorem blockRowImbalance_endpoints (b : UnitaryBlock) (hb : b.IsValid) (top : Bool) :
    -(1 / 2 : ℝ) ≤ blockRowImbalance top b + blockRowOrientation top b ∧
      -(1 / 2 : ℝ) ≤ blockRowImbalance top b - blockRowOrientation top b := by
  rcases hb with ⟨_, hshape, _, _⟩
  cases hs : b.shape <;> cases top <;>
    simp only [hs] at hshape <;>
    simp only [blockRowImbalance, blockRowSize, blockRowOrientation,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      UnitaryBlock.orientationOffset, hs] <;>
    first
    | simp only [hshape, sub_self, zero_div]; norm_num
    | rcases hshape with h | h
      all_goals
        have hr : (b.topSize : ℝ) + 1 = b.bottomSize ∨ (b.bottomSize : ℝ) + 1 = b.topSize := by
          first | exact Or.inl (by exact_mod_cast h) | exact Or.inr (by exact_mod_cast h)
        rcases hr with hr | hr <;> constructor <;> linarith

end ClassicalFPP.UnitaryRows

namespace ClassicalFPP.UnitaryBlockDatum
open ClassicalFPP.UnitaryRows

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- Extend the entry to a block absent from this row by the same weight formula. -/
def entry (r : Bool) (k : Fin d.length) : ℝ :=
  let c := (d.block k).content - d.rhoRadical k
  (if r then c + (d.block k).orientationOffset else c - (d.block k).orientationOffset) +
    d.noncompactShift r k

variable {a b : Fin d.length}

theorem entry_sum (r : Bool) (k : Fin d.length) :
    d.entry r k + d.entry (!r) k = 2 * (d.block k).content := by
  have split (P : Prop) [Decidable P] (a b : ℝ) :
      (if P then a + b else 0) = (if P then a else 0) + (if P then b else 0) := by
    split <;> simp
  cases r <;>
    simp only [entry, rhoRadical, noncompactShift, Bool.not_true, Bool.not_false, if_true,
      Bool.false_eq_true, if_false, split, Finset.sum_add_distrib] <;> ring

/-- The hypotheses on the blocks and the lattice, before checking dominance. -/
def IntegralRows : Prop :=
  (∀ k, (d.block k).IsValid) ∧ StrictMono (fun k ↦ (d.block k).content) ∧
  (∀ k, (Finset.univ.filter fun i ↦ d.topBlock i = k).card = (d.block k).topSize) ∧
  (∀ k, (Finset.univ.filter fun j ↦ d.bottomBlock j = k).card = (d.block k).bottomSize) ∧
  (∀ i, ∃ z : ℤ, d.lowestWeight.top i = z) ∧ ∀ j, ∃ z : ℤ, d.lowestWeight.bottom j = z

private theorem integral_entry (hd : d.IntegralRows) (r : Bool) (k : Fin d.length) :
    ∃ z : ℤ, d.entry r k = z := by
  obtain ⟨hv, _, ht, hb, top, bot⟩ := hd
  have either : (∃ z : ℤ, d.entry true k = z) ∨ (∃ z : ℤ, d.entry false k = z) := by
    rcases (Nat.zero_le (d.block k).topSize).lt_or_eq with h | h
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp ((ht k).symm ▸ h :
        0 < (Finset.univ.filter fun i ↦ d.topBlock i = k).card)
      left
      rw [← (Finset.mem_filter.mp hi).2]
      exact top i
    · have h' := (hv k).1
      rw [← h, zero_add, ← hb] at h'
      obtain ⟨j, hj⟩ := Finset.card_pos.mp h'
      right
      rw [← (Finset.mem_filter.mp hj).2]
      exact bot j
  have e := d.entry_sum true k
  simp only [Bool.not_true, UnitaryBlock.content] at e
  cases r <;> rcases either with ⟨z, hz⟩ | ⟨z, hz⟩ <;>
    first | exact ⟨z, hz⟩ | exact ⟨(d.block k).twiceContent - z, by rw [Int.cast_sub]; linarith⟩

theorem entry_step (r : Bool) (adj : a.val + 1 = b.val) :
    d.entry r b - d.entry r a =
      (d.block b).content - (d.block a).content +
      (blockRowImbalance r (d.block b) + blockRowOrientation r (d.block b)) +
      (blockRowImbalance r (d.block a) - blockRowOrientation r (d.block a)) := by
  let n (j : Fin d.length) := ((d.block j).topSize : ℝ) + (d.block j).bottomSize
  let s (j : Fin d.length) := (blockRowSize (!r) (d.block j) : ℝ)
  have rad : d.rhoRadical b - d.rhoRadical a = (n a + n b) / 2 := by
    unfold rhoRadical
    rw [← sub_div, ← sub_div, ← sub_div]
    exact congrArg (· / 2) (orderedSkewSum_step n adj)
  have nc : d.noncompactShift r b - d.noncompactShift r a = s a + s b := by
    cases r <;> exact orderedSkewSum_step s adj
  cases r <;>
    simp only [entry, n, s, blockRowImbalance, blockRowOrientation, blockRowSize,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at rad nc ⊢ <;>
    linarith

private theorem along {n : ℕ} {f : Fin n → ℝ}
    (h : ∀ i j : Fin n, i.val + 1 = j.val → f i ≤ f j) : Monotone f := by
  cases n with
  | zero => exact fun i ↦ i.elim0
  | succ n => exact Fin.monotone_iff_le_succ.mpr fun i ↦ h i.castSucc i.succ rfl

theorem entry_mono_of_integral (hd : d.IntegralRows) (r : Bool) : Monotone (d.entry r) := by
  apply along
  intro a b adj
  have diff := d.entry_step r adj
  have inc : (d.block a).content < (d.block b).content := hd.2.1 (show a < b by omega)
  have lo := (blockRowImbalance_endpoints _ (hd.1 a) r).2
  have hi := (blockRowImbalance_endpoints _ (hd.1 b) r).1
  have h : d.entry r a < d.entry r b + 1 := by linarith
  obtain ⟨x, hx⟩ := d.integral_entry hd r a
  obtain ⟨y, hy⟩ := d.integral_entry hd r b
  rw [hx, hy] at h ⊢
  exact_mod_cast Int.le_of_lt_add_one (show x < y + 1 by exact_mod_cast h)

theorem entry_mono (hd : d.IsValid) (r : Bool) : Monotone (d.entry r) := by
  obtain ⟨hv, hc, ht, hb, _, _, _, _, top, bot⟩ := hd
  exact d.entry_mono_of_integral ⟨hv, hc, ht, hb, top, bot⟩ r

end ClassicalFPP.UnitaryBlockDatum
