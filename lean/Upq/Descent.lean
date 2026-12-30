import Upq.Phi
import Upq.Degree

/-! # Section 4. Descent by the first constant segment -/

noncomputable section
open ClassicalFPP
namespace Upq
variable {p q r s : ℕ}

/-- The data selected by Lemma 2.2 at the first strict drop. Indices start at zero.
Only the comparison (6) at the first remaining lower position is required. -/
structure Segment (τ : UnitaryWeight p q) where
  k : Fin p
  t : ℕ
  a : ℤ
  b : ℤ
  kpos : 0 < k.val
  tle : t ≤ q
  start : ∀ i : Fin p, i.val < k.val → τ.top i = a
  drop : τ.top k < a
  bound : ∀ i : Fin p, τ.top i ≤ a
  before : ∀ j : Fin q, j.val < t → (b : ℝ) ≤ τ.bottom j
  boundary : ∀ h : t < q, τ.bottom ⟨t,h⟩ = b
  after : ∀ j : Fin q, t ≤ j.val → τ.bottom j ≤ b
  compare : t < q → (b : ℝ) + q - 1 - 2 * t ≤ τ.top k + p - 1 - 2 * k.val + 1

namespace Segment
variable {τ : UnitaryWeight p q} (C : Segment τ)

/-- The integer m of Lemma 4.1 in the nonconstant case. -/
def size : ℕ := (p - C.k.val) + (q - C.t)

theorem separates : Separates τ (initial p q C.k.val C.t) C.a C.b := by
  constructor
  · rintro (i | j) h
    · exact (C.start i (mem_initial_top.mp h)).symm.le
    · exact C.before j (mem_initial_bottom.mp h)
  · rintro (i | j) h
    · exact C.bound i
    · exact C.after j (le_of_not_gt (fun h' ↦ h (mem_initial_bottom.mpr h')))

/-- All positions through the image of the first remaining lower
position have upper entry zero. This includes the case t=q. -/
theorem upper_zero (hr : p + q ≤ r) (s : ℕ) (i : Fin r) (hi : i.val ≤ r - q + C.t) :
    (phi r s C.a C.b τ).top i = 0 := by
  simp only [phi, splice, attachEnds]
  split
  · exact max_eq_right (sub_nonpos.mpr (C.bound _))
  · split
    · rename_i h
      let j : Fin q := ⟨i.val - (r - q), by omega⟩
      have hle : (C.b : ℝ) ≤ τ.bottom j := by
        rcases lt_or_eq_of_le (show j.val ≤ C.t by dsimp [j]; omega) with hj | hj
        · exact C.before j hj
        · have hq : C.t < q := hj ▸ j.isLt
          have he : j = ⟨C.t, hq⟩ := Fin.ext hj
          exact (he ▸ C.boundary hq).symm.le
      exact min_eq_right (sub_nonneg.mpr hle)
    · rfl

/-- The long middle interval in the lower row has value −(p−q).
The entries preceding it can only be larger. -/
theorem lower_bound (r : ℕ) (j : Fin s) (hj : j.val < s - p + C.k.val) :
    -((p : ℝ) - q) ≤ (phi r s C.a C.b τ).bottom j := by
  simp only [phi, splice, attachEnds]
  apply neg_le_sub_iff_le_add.mpr
  split
  · linarith [le_max_right (τ.bottom ⟨j.val, by assumption⟩ - (C.b : ℝ)) 0]
  · split
    · rw [C.start _ (by dsimp; omega)]
      simp
    · simp

theorem upper_length (hr : p + q ≤ r) (C' : Segment (phi r s C.a C.b τ)) :
    r - q + C.t < C'.k.val := by
  let z : Fin r := ⟨0, Nat.zero_lt_of_lt C'.k.isLt⟩
  have hzero := C.upper_zero hr s z (by simp [z])
  have ha : (C'.a : ℝ) = 0 := (C'.start z C'.kpos).symm.trans hzero
  by_contra! hh
  exact (C'.drop.ne ((C.upper_zero hr s C'.k hh).trans ha.symm))

theorem lower_length (hr : p + q ≤ r) (hs : p + q ≤ s)
    (hrs : (r : ℤ) - s = C.a - C.b) (C' : Segment (phi r s C.a C.b τ)) :
    s - p + C.k.val ≤ C'.t := by
  have hlen := C.upper_length hr C'
  have hk := C.k.isLt
  have hk' := C'.k.isLt
  have ht : C.t < q := by omega
  by_contra! hshort
  have ht' : C'.t < s := by omega
  have he := C.lower_bound (s := s) r ⟨C'.t, ht'⟩ hshort
  rw [C'.boundary ht'] at he
  have hl : (r : ℝ) - q + C.t + 1 ≤ C'.k.val := by
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_le_iff_le_add]
    exact_mod_cast (show r + C.t + 1 ≤ C'.k.val + q by omega)
  have hl' : (C'.t : ℝ) + p ≤ (s : ℝ) + C.k.val := by
    exact_mod_cast (show C'.t + p ≤ s + C.k.val by omega)
  have hab : (r : ℝ) - s = (C.a : ℝ) - C.b := by exact_mod_cast hrs
  have hu : (phi r s C.a C.b τ).top C'.k ≤ 0 := by
    simp only [phi, splice, attachEnds]
    split
    · exact max_le (sub_nonpos.mpr (C.bound _)) le_rfl
    · split
      · exact min_le_right _ _
      · exact le_rfl
  linarith [C.compare ht, C.drop, C'.compare ht']

/-- Lemma 4.1 when the upper row after the lift is still nonconstant.
Any choice of the next initial union of blocks satisfying (6) suffices. -/
theorem decrease (hr : p + q ≤ r) (hs : p + q ≤ s)
    (hrs : (r : ℤ) - s = C.a - C.b) (C' : Segment (phi r s C.a C.b τ)) :
    C'.size < C.size := by
  have htop := C.upper_length hr C'
  have hbottom := C.lower_length hr hs hrs C'
  have hk := C.k.isLt
  have ht := C.tle
  have hk' := C'.k.isLt
  have ht' := C'.tle
  unfold size
  omega

end Segment
end Upq
