import ClassicalFPP.SectionSixInducingCompactExponents

/-! Compatibility of the full normalized inducing differential with
the integral compact exponents. -/

noncomputable section
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionFour

theorem unitarySplitExponent_reflection {p q : ℕ} (d : UnitaryBlockDatum p q)
    (e : Fin (p + q) ≃ d.SplitSlot) (i : Fin (p + q)) :
    d.splitExponent (e (unitarySplitReflection e i)) = -d.splitExponent (e i) := by
  let b := d.block (e i).1
  let j := (e i).2
  let n := b.topSize + b.bottomSize
  let m := min b.topSize b.bottomSize
  have hj : j.val < n := j.isLt
  have hm : 2 * m ≤ n := by dsimp [m, n]; omega
  have hr : j.rev.val = n - (j.val + 1) := rfl
  simp only [unitarySplitReflection, Equiv.apply_symm_apply]
  change (if h : j.rev.val < m then b.exponent ⟨j.rev.val, h⟩
    else if h : n - 1 - j.rev.val < m then -b.exponent ⟨n - 1 - j.rev.val, h⟩ else 0) =
      -(if h : j.val < m then b.exponent ⟨j.val, h⟩
        else if h : n - 1 - j.val < m then -b.exponent ⟨n - 1 - j.val, h⟩ else 0)
  by_cases hfront : j.val < m
  · have hnfront : ¬ j.rev.val < m := by omega
    have hback : n - 1 - j.rev.val < m := by omega
    rw [dif_neg hnfront, dif_pos hback, dif_pos hfront]
    apply congrArg (fun k : Fin m ↦ -b.exponent k)
    apply Fin.ext
    change n - 1 - j.rev.val = j.val
    omega
  · by_cases hback : n - 1 - j.val < m
    · have hrevfront : j.rev.val < m := by omega
      rw [dif_pos hrevfront, dif_neg hfront, dif_pos hback, neg_neg]
      apply congrArg b.exponent
      apply Fin.ext
      change j.rev.val = n - 1 - j.val
      omega
    · have hrevfront : ¬ j.rev.val < m := by omega
      have hrevback : ¬ n - 1 - j.rev.val < m := by omega
      rw [dif_neg hrevfront, dif_neg hrevback, dif_neg hfront, dif_neg hback, neg_zero]

theorem unitarySplitRho_reflection {p q : ℕ} (d : UnitaryBlockDatum p q)
    (e : Fin (p + q) ≃ d.SplitSlot) (i : Fin (p + q)) :
    d.splitRho (e (unitarySplitReflection e i)) = -d.splitRho (e i) := by
  let b := d.block (e i).1
  let j := (e i).2
  have hj : j.val < b.topSize + b.bottomSize := j.isLt
  have hr : j.rev.val + j.val + 1 = b.topSize + b.bottomSize := by
    change b.topSize + b.bottomSize - (j.val + 1) + j.val + 1 = _
    omega
  have hR : (j.rev.val : ℝ) + (j.val : ℝ) + 1 = (b.topSize + b.bottomSize : ℕ) := by exact_mod_cast hr
  simp only [unitarySplitReflection, Equiv.apply_symm_apply]
  change (((b.topSize + b.bottomSize : ℕ) : ℝ) - 1 - 2 * (j.rev.val : ℝ)) / 2 =
    -((((b.topSize + b.bottomSize : ℕ) : ℝ) - 1 - 2 * (j.val : ℝ)) / 2)
  linarith

theorem unitaryInducingCoefficient_pair {p q : ℕ} (d : UnitaryBlockDatum p q)
    (e : Fin (p + q) ≃ d.SplitSlot) (i : Fin (p + q)) :
    (d.leviContent (e i).1 + d.splitExponent (e i) + d.splitRho (e i)) +
      (d.leviContent (e (unitarySplitReflection e i)).1 +
        d.splitExponent (e (unitarySplitReflection e i)) +
        d.splitRho (e (unitarySplitReflection e i))) = 2 * d.leviContent (e i).1 := by
  rw [unitarySplitExponent_reflection, unitarySplitRho_reflection]
  simp only [unitarySplitReflection, Equiv.apply_symm_apply]
  ring

private theorem unitaryCompactExponent_factor {p q : ℕ} (d : UnitaryBlockDatum p q)
    (e : Fin (p + q) ≃ d.SplitSlot) (a : Fin (p + q) → ℤ)
    (ha : HasUnitaryCompactExponents e a) (i : Fin (p + q)) :
    (a i : ℝ) = (unitarySplitCharacterMultiplicity (e i) : ℝ) * d.leviContent (e i).1 := by
  have h := ha i
  dsimp only [unitarySplitCharacterMultiplicity]
  change (if (e i).2.val < min (d.block (e i).1).topSize (d.block (e i).1).bottomSize then
    (a i : ℝ) = 2 * d.leviContent (e i).1
    else if (d.block (e i).1).topSize ≠ (d.block (e i).1).bottomSize ∧
      (e i).2.val = min (d.block (e i).1).topSize (d.block (e i).1).bottomSize then
      (a i : ℝ) = d.leviContent (e i).1 else a i = 0) at h
  split_ifs at h ⊢ <;> simp_all

theorem unitaryCompactExponents_pair {p q : ℕ} (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (e : Fin (p + q) ≃ d.SplitSlot) (a : Fin (p + q) → ℤ)
    (ha : HasUnitaryCompactExponents e a) (i : Fin (p + q)) :
    (a i : ℝ) + (a (unitarySplitReflection e i) : ℝ) = 2 * d.leviContent (e i).1 := by
  rw [unitaryCompactExponent_factor d e a ha i,
    unitaryCompactExponent_factor d e a ha (unitarySplitReflection e i)]
  have hcontent : d.leviContent (e (unitarySplitReflection e i)).1 = d.leviContent (e i).1 := by
    simp only [unitarySplitReflection, Equiv.apply_symm_apply]
  rw [hcontent, ← add_mul, ← Int.cast_add, unitarySplitCharacterMultiplicity_pair hd e i]
  norm_num

/-- On the actual reflection-invariant compact split Cartan, the full
normalized differential equals the differential of its integral compact
character. Every assigned split parameter cancels with its own partner. -/
theorem unitaryNormalizedInducing_compact_sum {p q : ℕ} (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (e : Fin (p + q) ≃ d.SplitSlot) (a : Fin (p + q) → ℤ)
    (ha : HasUnitaryCompactExponents e a) (t : Fin (p + q) → ℂ)
    (ht : ∀ i, t (unitarySplitReflection e i) = t i) :
    (∑ i, ((d.leviContent (e i).1 + d.splitExponent (e i) + d.splitRho (e i) : ℝ) : ℂ) * t i) =
      ∑ i, (a i : ℂ) * t i := by
  let r := unitarySplitReflection e
  let f (i : Fin (p + q)) : ℂ :=
    ((d.leviContent (e i).1 + d.splitExponent (e i) + d.splitRho (e i) : ℝ) : ℂ) - (a i : ℂ)
  have hf (i : Fin (p + q)) : f i + f (r i) = 0 := by
    have hcoefficient := unitaryInducingCoefficient_pair d e i
    have hα := unitaryCompactExponents_pair d hd e a ha i
    have hR : (d.leviContent (e i).1 + d.splitExponent (e i) + d.splitRho (e i) - (a i : ℝ)) +
        (d.leviContent (e (r i)).1 + d.splitExponent (e (r i)) + d.splitRho (e (r i)) - (a (r i) : ℝ)) = 0 := by
      dsimp only [r]
      linarith
    dsimp only [f]
    exact_mod_cast hR
  have hz : ∑ i, f i * t i = 0 := by
    apply Finset.sum_ninvolution r
    · intro i
      rw [ht, ← add_mul, hf, zero_mul]
    · intro i hi hri
      have h := hf i
      rw [hri] at h
      have hfi : f i = 0 := by linear_combination (1 / 2 : ℂ) * h
      exact hi (by rw [hfi, zero_mul])
    · intro i
      exact Finset.mem_univ _
    · exact unitarySplitReflection_involutive e
  change (∑ i, (_ - _) * t i) = 0 at hz
  simp only [sub_mul, Finset.sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz

end ClassicalFPP.SectionSix
