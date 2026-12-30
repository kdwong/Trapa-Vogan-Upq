import ClassicalFPP.SectionSixParameters
import ClassicalFPP.SectionSixUnmatched
import ClassicalFPP.SectionSixBlocks

/-! The compact shape, plane degrees and real-line parities in Lemma 6.3. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {a b ε δ u s : ℕ} {α : Weight a} {β : Weight b}

theorem retained_le (β : Weight b) (u ε δ : ℕ) : retainedRank β u ε δ ≤ b :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin b)

/-- The retained small row in its original decreasing order. -/
def smallRow (β : Weight b) (u ε δ : ℕ) : Weight (retainedRank β u ε δ) :=
  tailWeight β (retained_le β u ε δ)

theorem zeroLength_tailWeight (hβ : Antitone β) (hs : s ≤ b) (hv : zeroLength β ≤ s) :
    zeroLength (tailWeight β hs) = zeroLength β := by
  have equivalence (i : Fin s) : s - zeroLength (tailWeight β hs) ≤ i.val ↔ s - zeroLength β ≤ i.val := by
    rw [← SectionFive.zero_iff_tail (SectionFive.tailWeight_antitone hβ hs)]
    change β (tailIndex hs i) = 0 ↔ _
    rw [SectionFive.zero_iff_tail hβ]
    change b - zeroLength β ≤ b - s + i.val ↔ _
    omega
  have h := SectionFive.zeroLength_le (tailWeight β hs)
  change zeroLength (tailWeight β hs) ≤ s at h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have := equivalence ⟨s - zeroLength β, by omega⟩
    simp only at this
    omega
  have := equivalence ⟨s - zeroLength (tailWeight β hs), by omega⟩
  simp only at this
  omega

theorem planeRank_le (lam : Weight s) : planeRank lam ≤ s := Nat.sub_le _ _

def planeDegrees (lam : Weight s) (i : Fin (planeRank lam)) : ℕ :=
  lam (Fin.castLE (planeRank_le lam) i)

/-- The parity subset may be any prescribed set of the required size.
In particular there is no choice of signs attached to a sorted list of
exponents, and distinct real lines may have equal exponents. -/
structure Exponents (lam : Weight s) (δ : ℕ) where
  y : Fin (planeRank lam) → ℝ
  x : Fin (2 * s + δ - 2 * planeRank lam) → ℝ
  odd : Finset (Fin (2 * s + δ - 2 * planeRank lam))
  count : odd.card = oddLineCount lam
  planes : ∀ i, 0 ≤ y i
  lines : ∀ i, 0 ≤ x i

/-- The residual data attached to a row with the bound from the site cutoff. -/
def datumOfRow (lam : Weight s) (d δ : ℕ) (anti : Antitone lam)
    (bound : ∀ i, lam i ≤ d + 1) (ν : Exponents lam δ) : IntegralDatum where
  d := d
  r := planeRank lam
  f := 2 * s + δ - 2 * planeRank lam
  l := planeDegrees lam
  y := ν.y
  x := ν.x
  odd := ν.odd
  degrees := fun i ↦ ⟨(residual_row_shape anti).2.1 _ i.isLt, bound _⟩
  ordered := fun _ _ h ↦ anti (Fin.le_def.mpr h)
  plane_nonneg := ν.planes
  line_nonneg := ν.lines
  odd_bound := by
    rw [ν.count]
    have := (residual_row_shape anti).1
    omega

namespace IntegralDatum

/-- The first row of the residual group has u compact coordinates,
all zero. The second row consists of the plane degrees, followed by
one entry for each odd line and then the complete zero tail. -/
structure HasShape (R : IntegralDatum) (lam : Weight s) (u ε δ : ℕ) : Prop where
  large : R.c + R.d = 2 * u + ε
  small : R.c = 2 * s + δ
  length : R.height + zeroLength lam = s
  planes : ∀ i : Fin R.r, ∀ j : Fin s, j.val = i.val → lam j = R.l i
  ones : ∀ j : Fin s, R.r ≤ j.val → j.val < R.height → lam j = 1
  zeros : ∀ j : Fin s, R.height ≤ j.val → lam j = 0

variable {R : IntegralDatum} {lam : Weight s}

theorem HasShape.parity (h : R.HasShape lam u ε δ) : R.d % 2 = (ε + δ) % 2 := by
  have hs := h.small
  have hl := h.large
  omega

theorem HasShape.line_number (h : R.HasShape lam u ε δ) :
    R.f = 2 * (zeroLength lam + R.odd.card) + δ := by
  have hs := h.small
  have ht := h.length
  unfold c at hs
  unfold height at ht
  omega

theorem HasShape.entry (h : R.HasShape lam u ε δ) (j : Fin s) (hj : j.val < R.r) :
    2 ≤ lam j := by
  rw [h.planes ⟨j.val, hj⟩ j rfl]
  exact (R.degrees _).1

theorem HasShape.positive (h : R.HasShape lam u ε δ) (j : Fin s) (hj : j.val < R.height) :
    0 < lam j := by
  rcases lt_or_ge j.val R.r with h' | h'
  · exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (h.entry j h')
  rw [h.ones j h' hj]
  exact Nat.one_pos

end IntegralDatum

def retainedDatum (hβ : Antitone β) (hdim : 2 * zeroLength β + δ ≤ 2 * u + ε)
    (ν : Exponents (smallRow β u ε δ) δ) : IntegralDatum :=
  datumOfRow (smallRow β u ε δ) (2 * u + ε - (2 * retainedRank β u ε δ + δ)) δ
    (retained_weight_bound hβ hdim).1 (retained_weight_bound hβ hdim).2 ν

theorem retainedDatum_shape (hβ : Antitone β) (hdim : 2 * zeroLength β + δ ≤ 2 * u + ε)
    (ν : Exponents (smallRow β u ε δ) δ) :
    (retainedDatum hβ hdim ν).HasShape (smallRow β u ε δ) u ε δ := by
  have anti : Antitone (smallRow β u ε δ) := (retained_weight_bound hβ hdim).1
  obtain ⟨hlen, _, hones, hzeros⟩ := residual_row_shape anti
  have hle := (retainedRank_bounds hβ hdim).2.1
  constructor
  · dsimp only [IntegralDatum.c, retainedDatum, datumOfRow]
    omega
  · dsimp only [IntegralDatum.c, retainedDatum, datumOfRow]
    omega
  · dsimp only [IntegralDatum.height, retainedDatum, datumOfRow]
    rw [ν.count]
    exact hlen
  · intro i j hj
    exact congrArg (smallRow β u ε δ) (Fin.ext hj)
  · dsimp only [IntegralDatum.height, retainedDatum, datumOfRow]
    rw [ν.count]
    exact hones
  dsimp only [IntegralDatum.height, retainedDatum, datumOfRow]
  rw [ν.count]
  exact hzeros

/-- Both row dimensions, the two parities, and the exact number of
one-dimensional inducing factors in Lemma 6.3. -/
theorem retained_dimensions (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hdim : 2 * zeroLength β + δ ≤ 2 * u + ε)
    (ν : Exponents (smallRow β u ε δ) δ) :
    let R := retainedDatum hβ hdim ν
    let s := retainedRank β u ε δ
    R.c = 2 * s + δ ∧ R.c + R.d = 2 * u + ε ∧
    R.d / 2 = u - s - (δ - ε) ∧ R.d % 2 = (ε - δ) + (δ - ε) ∧
    R.r + R.odd.card + zeroLength β = s ∧ R.f = 2 * (zeroLength β + R.odd.card) + δ := by
  intro R s
  have shape : R.HasShape (smallRow β u ε δ) u ε δ := retainedDatum_shape hβ hdim ν
  have hz : zeroLength (smallRow β u ε δ) = zeroLength β :=
    zeroLength_tailWeight hβ _ (retainedRank_bounds hβ hdim).1
  have hf := shape.line_number
  have ht := shape.length
  unfold IntegralDatum.height at ht
  rw [hz] at hf ht
  have hs : R.c = 2 * s + δ := shape.small
  have hl := shape.large
  exact ⟨hs, hl, by omega, by omega, ht, hf⟩

end ClassicalFPP.SectionSix
