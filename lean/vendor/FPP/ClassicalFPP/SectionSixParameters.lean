import ClassicalFPP.SectionSixGap
import ClassicalFPP.SectionSixSites

/-! The residual parameters and the four inequalities of Proposition 6.4. -/

noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionSix

/-- Standard data on SO₀(c+d,c) in the order in which the two compact rows
have been chosen. The planes have degrees at least two. The set `odd`
specifies the real lines carrying the sign character. -/
structure IntegralDatum where
  d : ℕ
  r : ℕ
  f : ℕ
  l : Fin r → ℕ
  y : Fin r → ℝ
  x : Fin f → ℝ
  odd : Finset (Fin f)
  degrees : ∀ a, 2 ≤ l a ∧ l a ≤ d + 1
  ordered : Antitone l
  plane_nonneg : ∀ a, 0 ≤ y a
  line_nonneg : ∀ i, 0 ≤ x i
  odd_bound : 2 * odd.card ≤ f

namespace IntegralDatum
variable (D : IntegralDatum)

def c := 2 * D.r + D.f

def height := D.r + D.odd.card

def center (a : Fin D.r) : ℝ := ((D.l a : ℝ) - 1) / 2

def spectrum : Set ℝ := residualSpectrum D.l D.y D.x (D.d / 2) (D.d % 2)

/-- The fixed zero in odd split signature is part of the Hermitian
condition on the residual infinitesimal character. -/
def SplitZero : Prop := D.d = 0 → D.c % 2 = 1 → ∃ i, D.x i = 0

/-- Precisely the restrictions on the set of moving lines in Proposition 6.4. -/
structure Admissible (I : Finset (Fin D.f)) : Prop where
  nonempty : I.Nonempty
  fixed_zero : D.d = 0 → D.c % 2 = 1 → ∃ i ∉ I, D.x i = 0
  sphere : ∀ i ∈ I, 0 < D.d → (D.d : ℝ) / 2 < D.x i
  sum : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 < D.x i + D.x j
  line : ∀ i ∈ I, ∀ j ∉ I, 1 < D.x i - D.x j
  plane : ∀ i ∈ I, ∀ a, ((D.l a : ℝ) + 1) / 2 < D.x i - D.y a

/-- The absolute values in the full Cartan, indexed with their multiplicities.
The values of `c₀` are the contents on the same Cartan and `v` is the
shifted inducing parameter, before taking absolute values. -/
structure InCoordinates {ι : Type*} (c₀ v : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c₀ i
  zero : ∀ i, c₀ i = 0 → v i = 0 ∨ ∃ j, |v i| = D.x j
  fixed : ∀ j : Fin (D.d / 2), fixedCoordinate (D.d % 2) j.val ∈ Set.range (fun i ↦ |v i|)
  lines : ∃ e : Fin D.f ↪ ι, ∀ i, c₀ (e i) = 0 ∧ |v (e i)| = D.x i
  planes : ∀ a, ∃ i, c₀ i = D.center a ∧ v i = D.center a + D.y a

/-- A strict separation at a nonempty upper interval of contents.
The signed coordinates on that interval lie strictly above all absolute
coordinates of its complement. -/
def Separated {ι : Type*} (c₀ v : ι → ℝ) : Prop :=
  ∃ (t h ℓ : ℝ), 0 < t ∧ 0 ≤ ℓ ∧ ℓ < h ∧ (∃ i, t ≤ c₀ i) ∧
    (∀ i, t ≤ c₀ i → h ≤ v i) ∧ (∀ i, c₀ i < t → |v i| ≤ ℓ)

/-- The two estimates on a positive unitary interval in the proof of
the ordinary-gap case. -/
def PositiveBounds {ι : Type*} (c₀ v : ι → ℝ) (ℓ h : ℝ) : Prop :=
  ∀ i, 0 < c₀ i → (h ≤ c₀ i → h ≤ v i) ∧ (c₀ i < h → |v i| ≤ ℓ)

theorem center_bounds (a : Fin D.r) : 0 < D.center a ∧ D.center a ≤ (D.d : ℝ) / 2 := by
  have hl : (2 : ℝ) ≤ D.l a := by exact_mod_cast (D.degrees a).1
  have hu : (D.l a : ℝ) ≤ D.d + 1 := by exact_mod_cast (D.degrees a).2
  unfold center
  constructor <;> linarith

theorem no_planes_of_split (hd : D.d = 0) : D.r = 0 := by
  by_contra hr
  have h := D.degrees ⟨0, Nat.pos_of_ne_zero hr⟩
  omega

theorem no_planes_of_mixed (hd : D.d = 1) (hne : ∀ a, D.center a ≠ 1 / 2) : D.r = 0 := by
  by_contra hr
  let a : Fin D.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have h := D.degrees a
  have h₂ : D.l a = 2 := by omega
  exact hne a (by norm_num [center, h₂])

variable {D} {ι : Type*} {c₀ v : ι → ℝ} (E : D.InCoordinates c₀ v)
  {ℓ h : ℝ} (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)

include E gap in
theorem InCoordinates.last_fixed_le (hd : 2 ≤ D.d) : (D.d : ℝ) / 2 - 1 ≤ ℓ := by
  let m := D.d / 2 - 1
  have eq : D.d = 2 * (m + 1) + D.d % 2 := by unfold m; omega
  have hb := fixed_string_bound gap (show D.d % 2 ≤ 1 by omega) m
    (fun j hj ↦ E.fixed ⟨j, by unfold m at hj; omega⟩)
  rw [fixed_string_last, ← eq] at hb
  exact hb

include E gap in
theorem InCoordinates.plane_low (bound : PositiveBounds c₀ v ℓ h) (a : Fin D.r) :
    D.y a + D.center a ≤ ℓ := by
  obtain ⟨i, hi, he⟩ := E.planes a
  obtain ⟨hpos, hle⟩ := D.center_bounds a
  have hc : D.center a < h := by
    by_cases hd : 2 ≤ D.d
    · linarith [E.last_fixed_le gap hd, gap.width]
    have hu : (D.d : ℝ) ≤ 1 := by exact_mod_cast (show D.d ≤ 1 by omega)
    linarith [gap.width, gap.nonneg]
  have hb := (bound i (hi.symm ▸ hpos)).2 (hi.symm ▸ hc)
  rw [he] at hb
  linarith [le_abs_self (D.center a + D.y a)]

/-- At an ordinary gap the moving set is defined by the given upper
endpoint, including every occurrence of that endpoint. -/
def highLines (D : IntegralDatum) (h : ℝ) : Finset (Fin D.f) :=
  Finset.univ.filter fun i ↦ h ≤ D.x i

include E gap in
theorem InCoordinates.ordinary (hz : D.SplitZero) (bound : PositiveBounds c₀ v ℓ h) :
    Separated c₀ v ∨ D.Admissible (D.highLines h) := by
  obtain ⟨e, he⟩ := E.lines
  have mem (i) : i ∈ D.highLines h ↔ h ≤ D.x i := by simp [highLines]
  have hh : 0 < h := by linarith [gap.width, gap.nonneg]
  have low (i) (hi : i ∉ D.highLines h) : D.x i ≤ ℓ := by
    have ha := gap.separates _ (Set.mem_range_self (f := fun j ↦ |v j|) (e i))
    rw [(he i).2] at ha
    exact ha.resolve_right (fun hg ↦ hi ((mem i).mpr hg))
  by_cases hi : (D.highLines h).Nonempty
  · right
    refine ⟨hi, ?_, ?_, ?_, ?_, ?_⟩
    · intro hd hc
      obtain ⟨i, hx⟩ := hz hd hc
      exact ⟨i, fun hm ↦ hh.not_ge ((mem i).mp hm |>.trans_eq hx), hx⟩
    · intro i hI hd
      have hg := (mem i).mp hI
      by_cases h₂ : 2 ≤ D.d
      · linarith [E.last_fixed_le gap h₂, gap.width]
      have hd' : D.d = 1 := by omega
      rw [hd', Nat.cast_one]
      linarith [gap.width, gap.nonneg]
    · intro i hI j hJ _
      linarith [(mem i).mp hI, (mem j).mp hJ, gap.width, gap.nonneg]
    · intro i hI j hJ
      linarith [(mem i).mp hI, low j hJ, gap.width]
    · intro i hI a
      have hp := E.plane_low gap bound a
      unfold center at hp
      linarith [(mem i).mp hI, gap.width]
  left
  have small (i) (hi' : c₀ i < h) : |v i| ≤ ℓ := by
    rcases (E.nonneg i).eq_or_lt with hz' | hp
    · rcases E.zero i hz'.symm with he' | ⟨j, hj⟩
      · simpa only [he', abs_zero] using gap.nonneg
      rw [hj]
      exact low j (fun hJ ↦ hi ⟨j, hJ⟩)
    exact (bound i hp).2 hi'
  obtain ⟨k, hk⟩ := gap.upper_mem
  change |v k| = h at hk
  have hk' : h ≤ c₀ k := by
    by_contra! lt
    have := small k lt
    rw [hk] at this
    linarith [gap.width]
  exact ⟨h, h, ℓ, hh, gap.nonneg, by linarith [gap.width], ⟨k, hk'⟩,
    fun i hg ↦ (bound i (hh.trans_le hg)).1 hg, small⟩

end IntegralDatum
end ClassicalFPP.SectionSix
