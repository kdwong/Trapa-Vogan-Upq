import ClassicalFPP.SectionSixDeformation
import ClassicalFPP.SectionThreeSpectral

/-! The numerical spectral alternatives in the integral orthogonal conclusion. -/

noncomputable section

namespace ClassicalFPP.SectionSix

/-- The absolute coordinates of the integral residual datum in Lemma 6.3.
The plane of degree `l` contributes content `(l-1)/2`. -/
def residualSpectrum {r f : ℕ} (l : Fin r → ℕ) (y : Fin r → ℝ)
    (x : Fin f → ℝ) (m σ : ℕ) : Set ℝ :=
  {z | (∃ j : Fin m, z = fixedCoordinate σ j.val) ∨
    (∃ i, z = x i) ∨
    ∃ a, z = y a + ((l a : ℝ) - 1) / 2 ∨ z = |y a - ((l a : ℝ) - 1) / 2|}

theorem fixed_string_bound {S : Set ℝ} {lo hi : ℝ} (gap : AbsoluteSpectralGap S lo hi)
    {σ : ℕ} (hσ : σ ≤ 1) (m : ℕ)
    (hm : ∀ j : ℕ, j ≤ m → fixedCoordinate σ j ∈ S) : fixedCoordinate σ m ≤ lo := by
  have h₀ : fixedCoordinate σ 0 ≤ lo := by
    rcases gap.separates _ (hm 0 (Nat.zero_le _)) with h | h
    · exact h
    · have hσ' : (σ : ℝ) ≤ 1 := by exact_mod_cast hσ
      dsimp [fixedCoordinate] at h
      linarith [gap.width, gap.nonneg]
  have hall (j : ℕ) (hj : j ≤ m) : fixedCoordinate σ j ≤ lo := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      have hp := ih (by omega)
      rcases gap.separates _ (hm (j + 1) hj) with h | h
      · exact h
      · dsimp [fixedCoordinate] at h hp
        push_cast at h
        linarith [gap.width]
  exact hall m le_rfl

/-- If the plane endpoints are low, the upper endpoint of a gap is a real
line exponent. In particular, the set of moving real lines is nonempty. -/
theorem exists_moving_line {r f m σ : ℕ} (l : Fin r → ℕ)
    (y : Fin r → ℝ) (x : Fin f → ℝ) (hσ : σ ≤ 1)
    (hl : ∀ a, 1 ≤ l a) (hy : ∀ a, 0 ≤ y a)
    {lo hi : ℝ} (gap : AbsoluteSpectralGap (residualSpectrum l y x m σ) lo hi)
    (hplanes : ∀ a, y a + ((l a : ℝ) - 1) / 2 ≤ lo) :
    ∃ i, hi ≤ x i := by
  rcases gap.upper_mem with ⟨j, he⟩ | ⟨i, he⟩ | ⟨a, he | he⟩
  · have h := fixed_string_bound gap hσ j.val (fun k hk ↦
      Or.inl ⟨⟨k, lt_of_le_of_lt hk j.isLt⟩, rfl⟩)
    rw [← he] at h
    linarith [gap.width]
  · exact ⟨i, he.le⟩
  · have := hplanes a
    rw [← he] at this
    linarith [gap.width]
  · have hl' : (1 : ℝ) ≤ l a := by exact_mod_cast hl a
    have hb : |y a - ((l a : ℝ) - 1) / 2| ≤ y a + ((l a : ℝ) - 1) / 2 :=
      abs_le.mpr ⟨by linarith [hy a], by linarith⟩
    have := hplanes a
    rw [← he] at hb
    linarith [gap.width]

theorem fixed_line_bound {r f m σ : ℕ} (l : Fin r → ℕ)
    (y : Fin r → ℝ) (x : Fin f → ℝ) {lo hi : ℝ}
    (gap : AbsoluteSpectralGap (residualSpectrum l y x m σ) lo hi)
    (i : Fin f) (hfixed : ¬ hi ≤ x i) : x i ≤ lo :=
  (gap.separates _ (Or.inr (Or.inl ⟨i, rfl⟩))).resolve_right hfixed

/-- The ordinary gap implies exactly the four strict inequalities of
Proposition 6.4. The unmatched-string bound is needed only for `d≥2`. -/
theorem ordinary_gap_bounds {lo hi x z y l : ℝ} {d : ℕ}
    (hlo : 0 ≤ lo) (hgap : lo + 1 < hi) (hx : hi ≤ x)
    (hz : z ≤ lo) (hy : y + (l - 1) / 2 ≤ lo)
    (hd : 2 ≤ d → (d : ℝ) / 2 - 1 ≤ lo) :
    (0 < d → (d : ℝ) / 2 < x) ∧ 1 < x - z ∧ (l + 1) / 2 < x - y ∧
      ∀ x' : ℝ, hi ≤ x' → 1 < x + x' := by
  constructor
  · intro hd₀
    by_cases he : 2 ≤ d
    · have := hd he
      linarith
    · have he' : d = 1 := by omega
      norm_num only [he', Nat.cast_one]
      linarith
  constructor
  · linarith
  constructor
  · linarith
  · intro x' hx'
    linarith

/-- In a type B terminal violation a residual fixed coordinate `1/2`
forces a contradiction. Thus an odd positive residual difference is one. -/
theorem typeB_residual_difference {d r f : ℕ} (hodd : d % 2 = 1)
    (l : Fin r → ℕ) (y : Fin r → ℝ) (x : Fin f → ℝ)
    {h : ℝ} (hh : 1 / 2 < h)
    (hleast : ∀ z ∈ residualSpectrum l y x (d / 2) 1, h ≤ z) : d = 1 := by
  by_contra hn
  have hd : 0 < d / 2 := by omega
  have hmem : (1 / 2 : ℝ) ∈ residualSpectrum l y x (d / 2) 1 :=
    Or.inl ⟨⟨0, hd⟩, by norm_num [fixedCoordinate]⟩
  have := hleast _ hmem
  linarith

/-- In even--even signature a positive even residual difference contributes
a fixed zero. If there is no spectral zero, the residual difference vanishes. -/
theorem typeD_residual_difference {d r f : ℕ} (heven : d % 2 = 0)
    (l : Fin r → ℕ) (y : Fin r → ℝ) (x : Fin f → ℝ)
    (hzero : 0 ∉ residualSpectrum l y x (d / 2) 0) : d = 0 := by
  by_contra hn
  have hd : 0 < d / 2 := by omega
  exact hzero (Or.inl ⟨⟨0, hd⟩, by norm_num [fixedCoordinate]⟩)

end ClassicalFPP.SectionSix
