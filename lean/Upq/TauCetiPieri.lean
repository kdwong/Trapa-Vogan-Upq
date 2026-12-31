/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted to Upq matrix units from GeneralLinear/Pieri.lean at
9a5cc9ccf8e5dc29d6fd1e212de824ac8db53632.
-/

import Upq.CompactModule
import Mathlib.Tactic.Abel
import Mathlib.Order.Interval.Finset.Fin

/-! # Tau Ceti's lowering formula for the dual defining representation -/

noncomputable section
namespace Upq.PieriFormula
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

def Bracket (E : Fin n → Fin n → Module.End ℂ M) : Prop :=
  ∀ i j k l x, E i j (E k l x) - E k l (E i j x) =
    (if j = k then E i l x else 0) - (if i = l then E k j x else 0)

structure Top (E : Fin n → Fin n → Module.End ℂ M) (mu : Fin n → ℝ) (v : M) : Prop where
  diag : ∀ i, E i i v = (mu i : ℂ) • v
  kill : ∀ i j, i < j → E i j v = 0

section Lowering

variable (mu : Fin n → ℝ) (v : M) (t : Fin n)

/-- The denominator `μₜ - μₛ + s - t - 1` of the lowering recursion. -/
private noncomputable def pieriDenom (s : Fin n) : ℂ :=
  (mu t : ℂ) - mu s + (((s : ℕ) - t - 1 : ℕ) : ℂ)

variable (E : Fin n → Fin n → Module.End ℂ M)

/-- The lowering vectors: `0` below `t`, `v` at `t`, and above `t` the recursion
`mₛ = (μₜ - μₛ + s - t - 1)⁻¹ • ∑_{k < s} Eₛₖ mₖ`. -/
noncomputable def pieriVec (s : Fin n) : M :=
  if s ≤ t then (if s = t then v else 0) else
    (pieriDenom mu t s)⁻¹ • ∑ k ∈ (Finset.Iio s).attach,
      E s k.val (pieriVec k.val)
termination_by (s : ℕ)
decreasing_by exact Fin.lt_def.mp (Finset.mem_Iio.mp k.property)

variable {mu v t E}
variable (br : Bracket E)

private theorem pieriVec_of_lt {s : Fin n} (h : s < t) : pieriVec mu v t E s = 0 := by
  rw [pieriVec]
  simp [h.le, h.ne]

theorem pieriVec_self : pieriVec mu v t E t = v := by
  rw [pieriVec]
  simp

private theorem pieriVec_of_gt {s : Fin n} (h : t < s) :
    pieriVec mu v t E s = (pieriDenom mu t s)⁻¹ •
      ∑ k ∈ Finset.Iio s, E s k (pieriVec mu v t E k) := by
  rw [pieriVec]
  simp only [h.not_ge, ite_false]
  rw [Finset.sum_attach (Finset.Iio s) fun k => E s k (pieriVec mu v t E k)]

include br in
/-- The lowering vector at `s` has weight `μ - εₜ + εₛ`. -/
theorem lie_single_self_pieriVec (hv : Top E mu v) (s k : Fin n) :
    E k k (pieriVec mu v t E s) =
      ((fun i ↦ (mu i : ℂ)) - Pi.single t (1 : ℂ) + Pi.single s (1 : ℂ) : Fin n → ℂ) k • pieriVec mu v t E s := by
  induction s using WellFoundedLT.induction generalizing k with
  | ind s ih =>
    rcases lt_trichotomy s t with hst | rfl | hts
    · simp [pieriVec_of_lt hst]
    · simp [pieriVec_self, hv.diag]
    · rw [pieriVec_of_gt hts, map_smul, map_sum, Finset.smul_sum, Finset.smul_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have he := br k k s r (pieriVec mu v t E r)
      rw [ih r (Finset.mem_Iio.mp hr) k,map_smul] at he
      rw [sub_eq_iff_eq_add.mp he,smul_comm _ ((pieriDenom mu t s)⁻¹)]
      congr 1
      simp only [Pi.add_apply,Pi.sub_apply,Pi.single_apply]
      split_ifs <;> subst_vars <;> first | omega | simp [add_smul,sub_smul] <;> abel

/-- The denominators above `t` are nonzero when `μ - εₜ` is dominant. -/
private theorem pieriDenom_ne_zero (hmut : ∀ s, t < s → mu s < mu t) {s : Fin n}
    (h : t < s) : pieriDenom mu t s ≠ 0 := by
  unfold pieriDenom
  have hh : 0 < mu t - mu s + ((s.val - t.val - 1 : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr (hmut s h)) (Nat.cast_nonneg _)
  exact_mod_cast hh.ne'

/-- The lowering recursion, read backwards: above `t`, the sum `∑_{k < s} Eₛₖ mₖ` is the
denominator times `mₛ`. -/
private theorem sum_lie_single_pieriVec_of_gt (hmut : ∀ s, t < s → mu s < mu t)
    {s : Fin n} (h : t < s) :
    ∑ k ∈ Finset.Iio s, E s k (pieriVec mu v t E k) =
      pieriDenom mu t s • pieriVec mu v t E s := by
  rw [pieriVec_of_gt h, smul_inv_smul₀ (pieriDenom_ne_zero hmut h)]

include br in
/-- The sum `∑_{k ≤ i} Eᵢₖ mₖ` is `(μₜ + i - t) • mᵢ`. Below `t` both sides vanish; at `t` it is
the weight of `v`; above `t` it combines the recursion with the weight of `mᵢ`. -/
private theorem sum_Iic_lie_single_pieriVec (hv : Top E mu v)
    (hmut : ∀ s, t < s → mu s < mu t) (i : Fin n) :
    ∑ k ∈ Finset.Iic i, E i k (pieriVec mu v t E k) =
      ((mu t : ℂ) + (((i : ℕ) - t : ℕ) : ℂ)) • pieriVec mu v t E i := by
  rcases lt_trichotomy i t with hit | rfl | hti
  · rw [pieriVec_of_lt hit, smul_zero]
    exact Finset.sum_eq_zero fun k hk => by
      rw [pieriVec_of_lt ((Finset.mem_Iic.mp hk).trans_lt hit), map_zero]
  · rw [← show insert i (Finset.Iio i) = Finset.Iic i by ext j; simp, Finset.sum_insert Finset.notMem_Iio_self,
      Finset.sum_eq_zero fun k hk => by rw [pieriVec_of_lt (Finset.mem_Iio.mp hk), map_zero],
      pieriVec_self, hv.diag]
    simp
  · rw [← show insert i (Finset.Iio i) = Finset.Iic i by ext j; simp, Finset.sum_insert Finset.notMem_Iio_self,
      sum_lie_single_pieriVec_of_gt hmut hti, lie_single_self_pieriVec br hv, ← add_smul]
    congr 1
    have hti' : (((i : ℕ) - t : ℕ) : ℂ) = (((i : ℕ) - t - 1 : ℕ) : ℂ) + 1 := by
      rw [← Nat.cast_add_one]
      congr 1
      rw [Fin.lt_def] at hti
      omega
    simp only [pieriDenom, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hti.ne']
    rw [hti']
    ring

include br in
/-- The sum `∑_{k < j} Eᵢₖ mₖ` for `i < j` is `(μₜ + j - t - 1) • mᵢ`, provided each `Eᵢₖ` with
`i < k < j` sends `mₖ` to `mᵢ`: the terms with `k ≤ i` are `sum_Iic_lie_single_pieriVec`, and the
`j - i - 1` remaining terms are each `mᵢ`. -/
private theorem sum_Iio_lie_single_pieriVec (hv : Top E mu v)
    (hmut : ∀ s, t < s → mu s < mu t) {i j : Fin n} (hij : i < j)
    (h : ∀ k ∈ Finset.Ioo i j,
      E i k (pieriVec mu v t E k) = pieriVec mu v t E i) :
    ∑ k ∈ Finset.Iio j, E i k (pieriVec mu v t E k) =
      ((mu t : ℂ) + (((j : ℕ) - t - 1 : ℕ) : ℂ)) • pieriVec mu v t E i := by
  have hlow : (Finset.Iio j).filter (· ≤ i) = Finset.Iic i := by
    ext k; simpa using fun hki : k ≤ i => hki.trans_lt hij
  have hhigh : (Finset.Iio j).filter (fun k => ¬k ≤ i) = Finset.Ioo i j := by
    ext k; simp [and_comm, not_le]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iio j) (· ≤ i), hlow, hhigh,
    sum_Iic_lie_single_pieriVec br hv hmut, Finset.sum_congr rfl h, Finset.sum_const, Fin.card_Ioo,
    ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
  by_cases hit : i < t
  · rw [pieriVec_of_lt hit, smul_zero, smul_zero]
  · congr 1
    rw [not_lt, Fin.le_def] at hit
    rw [Fin.lt_def] at hij
    rw [add_assoc, ← Nat.cast_add]
    congr 3
    omega

include br in
/-- The raising matrix units on the lowering vectors: `Eᵢⱼ mₛ` is `mᵢ` when `j = s` and `0`
otherwise. The proof is by strong induction on `s`; above `t` the bracket `[Eᵢⱼ, Eₛₖ]` is expanded
inside the recursion, and when `j = s` the coefficient of `mᵢ` is exactly the denominator. -/
theorem lie_single_pieriVec (hv : Top E mu v)
    (hmut : ∀ s, t < s → mu s < mu t) (s : Fin n) {i j : Fin n} (hij : i < j) :
    E i j (pieriVec mu v t E s) =
      if j = s then pieriVec mu v t E i else 0 := by
  induction s using WellFoundedLT.induction generalizing i j with
  | ind s ih =>
    rcases lt_trichotomy s t with hst | rfl | hts
    · rw [pieriVec_of_lt hst, map_zero]
      split_ifs with hjs
      · rw [pieriVec_of_lt (hij.trans (hjs ▸ hst))]
      · rfl
    · rw [pieriVec_self, hv.kill _ _ hij]
      split_ifs with hjs
      · rw [pieriVec_of_lt (hjs ▸ hij)]
      · rfl
    -- Above `t`, expand `Eᵢⱼ Eₛᵣ mᵣ = [Eᵢⱼ, Eₛᵣ] mᵣ + Eₛᵣ Eᵢⱼ mᵣ` inside the recursion.
    have hterm : ∀ r ∈ Finset.Iio s,
        E i j (E s r (pieriVec mu v t E r)) =
          ((if j = s then E i r (pieriVec mu v t E r)
              else 0) -
            if r = i then E s j (pieriVec mu v t E r)
              else 0) +
          if j = r then E s r (pieriVec mu v t E i)
            else 0 := by
      intro r hr
      have hrs := Finset.mem_Iio.mp hr
      rw [sub_eq_iff_eq_add.mp (br i j s r _), ih r hrs hij]
      split_ifs <;> subst_vars <;> first | omega | rfl | simp only [map_zero]
    rw [pieriVec_of_gt hts, map_smul, map_sum, Finset.sum_congr rfl hterm,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq]
    by_cases hjs : j = s
    · -- The coefficient at `i` collects `(μₜ + s - t - 1 - μₛ) • mᵢ`.
      subst hjs
      have hsum := sum_Iio_lie_single_pieriVec br hv hmut hij fun r hr =>
        (ih r (Finset.mem_Ioo.mp hr).2 (Finset.mem_Ioo.mp hr).1).trans (if_pos rfl)
      simp only [↓reduceIte]
      rw [if_pos (Finset.mem_Iio.mpr hij), if_neg Finset.notMem_Iio_self, add_zero,
        hsum, lie_single_self_pieriVec br hv, ← sub_smul, smul_smul]
      convert one_smul ℂ (pieriVec mu v t E i) using 2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hts.ne',
        Pi.single_eq_of_ne hij.ne', sub_zero, add_zero]
      rw [inv_mul_eq_one₀ (pieriDenom_ne_zero hmut hts), pieriDenom]
      ring
    · -- Otherwise the two moved terms cancel or vanish.
      simp only [hjs, ↓reduceIte, Finset.sum_const_zero, zero_sub]
      by_cases hjs' : j < s
      · rw [if_pos (Finset.mem_Iio.mpr (hij.trans hjs')),
          if_pos (Finset.mem_Iio.mpr hjs'), neg_add_cancel, smul_zero]
      · have hsj : s < j := lt_of_le_of_ne (not_lt.mp hjs') (Ne.symm hjs)
        rw [if_neg fun h => hjs' (Finset.mem_Iio.mp h), add_zero]
        by_cases his : i < s
        · rw [if_pos (Finset.mem_Iio.mpr his), ih i his hsj, if_neg hij.ne', neg_zero,
            smul_zero]
        · rw [if_neg fun h => his (Finset.mem_Iio.mp h), neg_zero, smul_zero]

theorem pieriVec_mem (S : Submodule ℂ M) (hv : v ∈ S)
    (hs : ∀ i j, ∀ x ∈ S, E i j x ∈ S) (s : Fin n) : pieriVec mu v t E s ∈ S := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    rcases lt_trichotomy s t with h|rfl|h
    · rw [pieriVec_of_lt h]; exact S.zero_mem
    · rw [pieriVec_self]; exact hv
    · rw [pieriVec_of_gt h]
      exact S.smul_mem _ (S.sum_mem fun i hi ↦ hs _ _ _ (ih _ (Finset.mem_Iio.mp hi)))

end Lowering
end Upq.PieriFormula
