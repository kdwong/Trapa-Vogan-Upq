import ClassicalFPP.RationalFirstLevel
import TauCeti.LinearAlgebra.RootSystem.DynkinType

noncomputable section

open LieAlgebra
open scoped BigOperators

namespace ClassicalFPP

namespace ClassicalCoordinates

private def tail {r : ℕ} (d : Fin r → ℝ) (i : Fin (r + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ i.val ≤ j.val), d j

private theorem tail_last {r : ℕ} (d : Fin r → ℝ) : tail d (Fin.last r) = 0 := by
  simp [tail, Fin.val_last, Nat.not_le_of_gt, Fin.isLt]

private theorem tail_sub {r : ℕ} (d : Fin r → ℝ) (i : Fin r) :
    tail d i.castSucc - tail d i.succ = d i := by
  classical
  have hs : Finset.univ.filter (fun j : Fin r ↦ i.castSucc.val ≤ j.val) =
      insert i (Finset.univ.filter (fun j : Fin r ↦ i.succ.val ≤ j.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  rw [tail, tail, hs, Finset.sum_insert (by simp)]
  exact add_sub_cancel_right _ _

/-- The oriented adjacent differences for a chamber of type A. -/
def adjacentA {r : ℕ} (x : Fin (r + 1) → ℝ) (i : Fin r) : ℝ :=
  x i.castSucc - x i.succ

/-- The terminal entry is twice the last coordinate in type B and the
last coordinate in type C. -/
def adjacentBC {r : ℕ} (m : ℝ) (x : Fin (r + 1) → ℝ) : Fin (r + 1) → ℝ :=
  Fin.lastCases (m * x (Fin.last r)) (adjacentA x)

/-- The last two entries are the difference and the sum at the type D fork. -/
def adjacentD {r : ℕ} (x : Fin (r + 2) → ℝ) : Fin (r + 2) → ℝ :=
  Fin.lastCases (x (Fin.last r).castSucc + x (Fin.last (r + 1))) (adjacentA x)

/-- Adjacent differences determine the weight up to common translation.
These coordinates use the representative with last coordinate zero. -/
theorem exists_adjacentA {r : ℕ} (d : Fin r → ℝ) :
    ∃ x : Fin (r + 1) → ℝ, x (Fin.last r) = 0 ∧ adjacentA x = d :=
  ⟨tail d, tail_last d, funext (tail_sub d)⟩

theorem exists_adjacentBC {r : ℕ} {m : ℝ} (hm : m ≠ 0) (d : Fin (r + 1) → ℝ) :
    ∃ x : Fin (r + 1) → ℝ, adjacentBC m x = d := by
  let x (i : Fin (r + 1)) := tail (fun j : Fin r ↦ d j.castSucc) i + d (Fin.last r) / m
  refine ⟨x, ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [adjacentBC, x, tail_last, mul_div_cancel₀, hm]
  · rw [adjacentBC, Fin.lastCases_castSucc]
    change tail (fun k : Fin r ↦ d k.castSucc) j.castSucc + d (Fin.last r) / m -
      (tail (fun k : Fin r ↦ d k.castSucc) j.succ + d (Fin.last r) / m) = d j.castSucc
    rw [add_sub_add_right_eq_sub, tail_sub]

theorem exists_adjacentD {r : ℕ} (d : Fin (r + 2) → ℝ) :
    ∃ x : Fin (r + 2) → ℝ, adjacentD x = d := by
  let a := d (Fin.last r).castSucc
  let b := d (Fin.last (r + 1))
  let z (i : Fin (r + 1)) := tail (fun j : Fin r ↦ d j.castSucc.castSucc) i + (a + b) / 2
  let x : Fin (r + 2) → ℝ := Fin.lastCases ((b - a) / 2) z
  refine ⟨x, ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [adjacentD, Fin.lastCases_last, x, Fin.lastCases_castSucc, z, tail_last, zero_add]
    change (a + b) / 2 + (b - a) / 2 = b
    ring
  · rw [adjacentD, Fin.lastCases_castSucc]
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · change x (Fin.last r).castSucc - x (Fin.last r).succ = a
      have hlast : (Fin.last r).succ = Fin.last (r + 1) := Fin.ext rfl
      rw [hlast]
      simp only [x, Fin.lastCases_castSucc, Fin.lastCases_last, z, tail_last, zero_add]
      ring
    · change x k.castSucc.castSucc - x k.castSucc.succ = d k.castSucc.castSucc
      have hs : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
      rw [hs]
      simp only [x, Fin.lastCases_castSucc, z, add_sub_add_right_eq_sub, tail_sub]

end ClassicalCoordinates

namespace PositiveCartan.DominantRealParameter

open ClassicalCoordinates

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {C : PositiveCartan g} (Λ : C.DominantRealParameter)

/-- In a supplied Dynkin ordering, the FPP test is the test on the corresponding
list of actual simple-coroot values. -/
theorem outsideFPP_iff_ordered {n : ℕ} (e : Fin n ≃ C.rootBase.support)
    (d : Fin n → ℝ) (hd : ∀ i, Λ.pairCoroot (e i).val = d i) :
    Λ.OutsideFPP ↔ ∃ i, 1 < d i := by
  constructor
  · rintro ⟨α, hα, h⟩
    let j : C.rootBase.support := ⟨α, hα⟩
    refine ⟨e.symm j, ?_⟩
    rw [← hd, e.apply_symm_apply]
    exact h
  · rintro ⟨i, hi⟩
    exact ⟨(e i).val, (e i).property, (hd i).symm ▸ hi⟩

theorem exists_typeA_coroot_coordinates {r : ℕ}
    (ht : TauCeti.HasCartanType C.rootSystem C.rootBase (.A r)) :
    ∃ (e : Fin r ≃ C.rootBase.support) (x : Fin (r + 1) → ℝ),
      x (Fin.last r) = 0 ∧
      (∀ i, Λ.pairCoroot (e i).val = adjacentA x i) ∧
      (Λ.OutsideFPP ↔ ∃ i, 1 < adjacentA x i) := by
  obtain ⟨s, _⟩ := (TauCeti.hasCartanType_iff C.rootBase (.A r)).mp ht
  obtain ⟨x, hx, he⟩ := exists_adjacentA (fun i ↦ Λ.pairCoroot (s.symm i).val)
  have h i := (congrFun he i).symm
  exact ⟨s.symm, x, hx, h, Λ.outsideFPP_iff_ordered s.symm _ h⟩

private theorem exists_typeBC_coroot_coordinates {r : ℕ} {m : ℝ} (hm : m ≠ 0)
    (e : Fin (r + 1) ≃ C.rootBase.support) :
    ∃ x : Fin (r + 1) → ℝ,
      (∀ i, Λ.pairCoroot (e i).val = adjacentBC m x i) ∧
      (Λ.OutsideFPP ↔ (∃ i : Fin r, 1 < adjacentA x i) ∨ 1 < m * x (Fin.last r)) := by
  obtain ⟨x, hx⟩ := exists_adjacentBC hm (fun i ↦ Λ.pairCoroot (e i).val)
  have h i := (congrFun hx i).symm
  refine ⟨x, h, (Λ.outsideFPP_iff_ordered e _ h).trans ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro hi
      exact Or.inr (by simpa [adjacentBC] using hi)
    · intro hi
      exact Or.inl ⟨j, by simpa [adjacentBC] using hi⟩
  · rintro (⟨i, hi⟩ | hi)
    · exact ⟨i.castSucc, by simpa [adjacentBC] using hi⟩
    · exact ⟨Fin.last r, by simpa [adjacentBC] using hi⟩

theorem exists_typeB_coroot_coordinates {r : ℕ}
    (ht : TauCeti.HasCartanType C.rootSystem C.rootBase (.B (r + 1))) :
    ∃ (e : Fin (r + 1) ≃ C.rootBase.support) (x : Fin (r + 1) → ℝ),
      (∀ i, Λ.pairCoroot (e i).val = adjacentBC 2 x i) ∧
      (Λ.OutsideFPP ↔ (∃ i : Fin r, 1 < adjacentA x i) ∨ 1 < 2 * x (Fin.last r)) := by
  obtain ⟨s, _⟩ := (TauCeti.hasCartanType_iff C.rootBase (.B (r + 1))).mp ht
  obtain ⟨x, h, hx⟩ := Λ.exists_typeBC_coroot_coordinates (m := 2) (by norm_num) s.symm
  exact ⟨s.symm, x, h, hx⟩

theorem exists_typeC_coroot_coordinates {r : ℕ}
    (ht : TauCeti.HasCartanType C.rootSystem C.rootBase (.C (r + 1))) :
    ∃ (e : Fin (r + 1) ≃ C.rootBase.support) (x : Fin (r + 1) → ℝ),
      (∀ i, Λ.pairCoroot (e i).val = adjacentBC 1 x i) ∧
      (Λ.OutsideFPP ↔ (∃ i : Fin r, 1 < adjacentA x i) ∨ 1 < x (Fin.last r)) := by
  obtain ⟨s, _⟩ := (TauCeti.hasCartanType_iff C.rootBase (.C (r + 1))).mp ht
  obtain ⟨x, h, hx⟩ := Λ.exists_typeBC_coroot_coordinates (m := 1) one_ne_zero s.symm
  exact ⟨s.symm, x, h, by simpa only [one_mul] using hx⟩

theorem exists_typeD_coroot_coordinates {r : ℕ}
    (ht : TauCeti.HasCartanType C.rootSystem C.rootBase (.D (r + 2))) :
    ∃ (e : Fin (r + 2) ≃ C.rootBase.support) (x : Fin (r + 2) → ℝ),
      (∀ i, Λ.pairCoroot (e i).val = adjacentD x i) ∧
      (Λ.OutsideFPP ↔ (∃ i : Fin (r + 1), 1 < adjacentA x i) ∨
        1 < x (Fin.last r).castSucc + x (Fin.last (r + 1))) := by
  obtain ⟨s, _⟩ := (TauCeti.hasCartanType_iff C.rootBase (.D (r + 2))).mp ht
  obtain ⟨x, hx⟩ := exists_adjacentD (fun i ↦ Λ.pairCoroot (s.symm i).val)
  have h i := (congrFun hx i).symm
  refine ⟨s.symm, x, h, (Λ.outsideFPP_iff_ordered s.symm _ h).trans ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro hi
      exact Or.inr (by simpa [adjacentD] using hi)
    · intro hi
      exact Or.inl ⟨j, by simpa [adjacentD] using hi⟩
  · rintro (⟨i, hi⟩ | hi)
    · exact ⟨i.castSucc, by simpa [adjacentD] using hi⟩
    · exact ⟨Fin.last (r + 1), by simpa [adjacentD] using hi⟩

end PositiveCartan.DominantRealParameter
end ClassicalFPP
