import AlgebraicFPP.Symplectic.UnitaryInducingOrientations
import ClassicalFPP.SectionFourUnitaryReversalValidity

/-! Changing several orientations in a valid unitary datum. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ClassicalFPP
namespace UnitaryBlockDatum
open SectionFour

variable {p q : ℕ} (d : UnitaryBlockDatum p q)
  {s t : Fin d.length → Bool}

/-- Change the orientations one at a time, only at positions where
the two prescribed choices differ. -/
theorem orient_induction (P : (Fin d.length → Bool) → Prop) (h : P s)
    (step : ∀ k, s k ≠ t k → ∀ a b : Fin d.length → Bool,
      a k ≠ b k → (∀ l, l ≠ k → a l = b l) → P a → P b) : P t := by
  let u (S : Finset (Fin d.length)) (i : Fin d.length) := if i ∈ S then t i else s i
  have aux (S : Finset (Fin d.length)) : P (u S) := by
    induction S using Finset.induction_on with
    | empty => simpa [u] using h
    | @insert k S hk ih =>
      have he (l) (hl : l ≠ k) : u S l = u (insert k S) l := by simp [u,hl]
      by_cases hn : s k = t k
      · have e : u S = u (insert k S) := by
          funext l
          by_cases h' : l = k
          · subst l; simp [u,hk,hn]
          exact he l h'
        exact e ▸ ih
      exact step k hn _ _ (by simp [u,hk,hn]) he ih
  simpa [u] using aux Finset.univ

/-- A single change of orientation reverses just the indicated block. -/
theorem orient_step (k : Fin d.length) (hn : s k ≠ t k)
    (he : ∀ l, l ≠ k → s l = t l) :
    d.orient t = (d.orient s).reversed k := by
  unfold orient reversed
  congr 1
  funext j
  by_cases h : j = k
  · subst j
    cases hs : s k <;> cases ht : t k <;> cases e : (d.block k).shape <;>
      simp [hs,ht,e,UnitaryBlock.reversed] at hn ⊢
  simp [h,he j h]

theorem orient_valid (hd : d.IsValid) (b : Fin d.length → Bool) : (d.orient b).IsValid := by
  apply d.orient_induction (s := fun _ ↦ false) (fun a ↦ (d.orient a).IsValid) hd
  intro k _ a c hn he h
  rw [d.orient_step k hn he]
  exact unitaryDatum_reversed_isValid (d.orient a) k h

theorem orient_eq_of_not_parallelogram (k : Fin d.length)
    (h : ¬ (d.block k).IsParallelogram) (he : ∀ l, l ≠ k → s l = t l) :
    d.orient s = d.orient t := by
  unfold orient
  congr 1
  funext j
  by_cases h' : j = k
  · subst j
    cases e : (d.block k).shape <;>
      simp [UnitaryBlock.IsParallelogram,UnitaryBlock.reversed,e] at h ⊢
  simp [he j h']

end UnitaryBlockDatum

end ClassicalFPP
