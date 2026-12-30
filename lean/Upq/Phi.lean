import Upq.Rows

/-! # Section 3. The map Φ of (8) and the isometry in (11) -/

noncomputable section
open ClassicalFPP Finset
namespace Upq

variable {p q r s : ℕ}

/-- The positive entries of the first row, then zeros, then the negative
entries of the second row, retaining their original order. -/
def splice (r : ℕ) (a b : ℤ) (x : Fin p → ℝ) (y : Fin q → ℝ) : Fin r → ℝ :=
  attachEnds r (fun i ↦ max (x i - a) 0) (fun j ↦ min (y j - b) 0)

def phi (r s : ℕ) (a b : ℤ) (μ : UnitaryWeight p q) : UnitaryWeight r s :=
  ⟨splice r a b μ.top μ.bottom,
    fun i ↦ splice s b a μ.bottom μ.top i - ((p : ℝ) - q)⟩

theorem splice_antitone (r : ℕ) (a b : ℤ) {x : Fin p → ℝ} {y : Fin q → ℝ}
    (hx : Antitone x) (hy : Antitone y) : Antitone (splice r a b x y) :=
  attachEnds_antitone (fun _ _ h ↦ max_le_max (sub_le_sub_right (hx h) _) le_rfl)
    (fun _ _ h ↦ min_le_min (sub_le_sub_right (hy h) _) le_rfl)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ min_le_right _ _)

theorem splice_integral (r : ℕ) (a b : ℤ) {x : Fin p → ℝ} {y : Fin q → ℝ}
    (hx : ∀ i, ∃ n : ℤ, x i = n) (hy : ∀ j, ∃ n : ℤ, y j = n)
    (i : Fin r) : ∃ n : ℤ, splice r a b x y i = n := by
  unfold splice
  rcases attachEnds_cases _ _ i with ⟨j, h⟩ | ⟨j, h⟩ | h
  · obtain ⟨m, hm⟩ := hx j
    refine ⟨max (m - a) 0, ?_⟩
    rw [h, hm]
    push_cast
    rfl
  · obtain ⟨m, hm⟩ := hy j
    refine ⟨min (m - b) 0, ?_⟩
    rw [h, hm]
    push_cast
    rfl
  · exact ⟨0, h.trans (Int.cast_zero.symm)⟩

theorem phi_dominant (r s : ℕ) (a b : ℤ) (μ : Dominant p q) :
    (phi r s a b μ.val).IsDominantIntegral := by
  obtain ⟨hx, hy, ix, iy⟩ := μ.property
  refine ⟨splice_antitone r a b hx hy, fun i j hij ↦ ?_, splice_integral r a b ix iy, ?_⟩
  · exact sub_le_sub_right (splice_antitone s b a hy hx hij) _
  · intro i
    obtain ⟨n, hn⟩ := splice_integral s b a iy ix i
    refine ⟨n - (p - q : ℤ), ?_⟩
    simp only [phi, hn, Int.cast_sub, Int.cast_natCast]

def liftType (r s : ℕ) (a b : ℤ) (μ : Dominant p q) : Dominant r s :=
  ⟨_, phi_dominant r s a b μ⟩

theorem split_abs (x y c : ℝ) :
    |max (x - c) 0 - max (y - c) 0| + |min (x - c) 0 - min (y - c) 0| = |x - y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max (sub_le_sub_right h _) le_rfl)),
      abs_of_nonneg (sub_nonneg.mpr (min_le_min (sub_le_sub_right h _) le_rfl)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [max_add_min (x - c) 0, max_add_min (y - c) 0]
  · rw [abs_of_nonpos (sub_nonpos.mpr (max_le_max (sub_le_sub_right h _) le_rfl)),
      abs_of_nonpos (sub_nonpos.mpr (min_le_min (sub_le_sub_right h _) le_rfl)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [max_add_min (x - c) 0, max_add_min (y - c) 0]

theorem splice_distance (hr : p + q ≤ r) (a b : ℤ)
    (x u : Fin p → ℝ) (y v : Fin q → ℝ) :
    ∑ i, |splice r a b x y i - splice r a b u v i| =
      (∑ i, |max (x i - a) 0 - max (u i - a) 0|) +
        ∑ j, |min (y j - b) 0 - min (v j - b) 0| := by
  let A := fun i ↦ max (x i - a) 0 - max (u i - a) 0
  let B := fun j ↦ min (y j - b) 0 - min (v j - b) 0
  have he (i : Fin r) : splice r a b x y i - splice r a b u v i = attachEnds r A B i := by
    unfold splice attachEnds
    split_ifs <;> simp [A, B]
  simp only [he]
  exact sum_attachEnds hr A B (fun _ z ↦ |z|) (fun _ ↦ abs_zero)

/-- The equality in (11) holds for all weights, including those having
entries equal to the two dividing values. -/
theorem delta_phi (hr : p + q ≤ r) (hs : p + q ≤ s) (a b : ℤ) (μ τ : UnitaryWeight p q) :
    delta (phi r s a b μ) (phi r s a b τ) = delta μ τ := by
  have h (n : ℕ) (c : ℝ) (x y : Fin n → ℝ) :
      (∑ i, |max (x i - c) 0 - max (y i - c) 0|) +
      (∑ i, |min (x i - c) 0 - min (y i - c) 0|) = ∑ i, |x i - y i| := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ split_abs _ _ _
  simp only [delta, Fintype.sum_sum_type, entry_top, entry_bottom, phi,
    sub_sub_sub_cancel_right, splice_distance hr, splice_distance (show q + p ≤ s by omega)]
  rw [← h p a μ.top τ.top, ← h q b μ.bottom τ.bottom]
  ring

end Upq
