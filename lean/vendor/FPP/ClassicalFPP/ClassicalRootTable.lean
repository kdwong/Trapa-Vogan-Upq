import ClassicalFPP.ClassicalCorootInequalities
import Mathlib.Order.Fin.Basic

noncomputable section

open LieAlgebra
open ClassicalFPP.ClassicalCoordinates

namespace ClassicalFPP.PositiveCartan.DominantRealParameter

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {C : PositiveCartan g} (Λ : C.DominantRealParameter)

private theorem nonneg_pairing (α : C.rootBase.support) : 0 ≤ Λ.pairCoroot α.val :=
  Λ.property α.val α.property

/-- The ordered signed coordinates in the type A row of the paper. -/
theorem exists_typeA_table_coordinates {r : ℕ}
    (ht : TauCeti.HasCartanType C.rootSystem C.rootBase (.A r)) :
    ∃ (e : Fin r ≃ C.rootBase.support) (a : Fin (r + 1) → ℝ),
      Antitone a ∧ (∀ i, Λ.pairCoroot (e i).val = adjacentA a i) ∧
      (Λ.OutsideFPP ↔ ∃ i, 1 < adjacentA a i) := by
  obtain ⟨e, a, _, he, hiff⟩ := Λ.exists_typeA_coroot_coordinates ht
  refine ⟨e, a, Fin.antitone_iff_succ_le.mpr fun i ↦ ?_, he, hiff⟩
  have h := Λ.nonneg_pairing (e i)
  rw [he i] at h
  exact sub_nonneg.mp h

private theorem antitone_and_nonneg_of_adjacentBC {r : ℕ} {m : ℝ}
    (hm : 0 < m) {e : Fin (r + 1) ≃ C.rootBase.support} {a : Fin (r + 1) → ℝ}
    (he : ∀ i, Λ.pairCoroot (e i).val = adjacentBC m a i) :
    Antitone a ∧ ∀ i, 0 ≤ a i := by
  have ha : Antitone a := Fin.antitone_iff_succ_le.mpr fun i ↦ by
    have h := Λ.nonneg_pairing (e i.castSucc)
    rw [he, adjacentBC, Fin.lastCases_castSucc] at h
    exact sub_nonneg.mp h
  have hl := Λ.nonneg_pairing (e (Fin.last r))
  rw [he, adjacentBC, Fin.lastCases_last] at hl
  have hn : 0 ≤ a (Fin.last r) := nonneg_of_mul_nonneg_right hl hm
  exact ⟨ha, fun i ↦ hn.trans (ha (Fin.le_last i))⟩

/-- The ordered nonnegative coordinates in the type B row, with terminal upper bound on
twice the last coordinate. -/
theorem exists_typeB_table_coordinates {r : ℕ}
    (ht : TauCeti.HasCartanType C.rootSystem C.rootBase (.B (r + 1))) :
    ∃ (e : Fin (r + 1) ≃ C.rootBase.support) (a : Fin (r + 1) → ℝ),
      Antitone a ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, Λ.pairCoroot (e i).val = adjacentBC 2 a i) ∧
      (Λ.OutsideFPP ↔ (∃ i : Fin r, 1 < adjacentA a i) ∨ 1 < 2 * a (Fin.last r)) := by
  obtain ⟨e, a, he, hiff⟩ := Λ.exists_typeB_coroot_coordinates ht
  obtain ⟨hm, hn⟩ := Λ.antitone_and_nonneg_of_adjacentBC (by norm_num) he
  exact ⟨e, a, hm, hn, he, hiff⟩

/-- The ordered nonnegative coordinates in the type C row. -/
theorem exists_typeC_table_coordinates {r : ℕ}
    (ht : TauCeti.HasCartanType C.rootSystem C.rootBase (.C (r + 1))) :
    ∃ (e : Fin (r + 1) ≃ C.rootBase.support) (a : Fin (r + 1) → ℝ),
      Antitone a ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, Λ.pairCoroot (e i).val = adjacentBC 1 a i) ∧
      (Λ.OutsideFPP ↔ (∃ i : Fin r, 1 < adjacentA a i) ∨ 1 < a (Fin.last r)) := by
  obtain ⟨e, a, he, hiff⟩ := Λ.exists_typeC_coroot_coordinates ht
  obtain ⟨hm, hn⟩ := Λ.antitone_and_nonneg_of_adjacentBC zero_lt_one he
  exact ⟨e, a, hm, hn, he, hiff⟩

/-- The type D row uses absolute values and replaces the two last signed pairings by
their maximum. Only the differences preceding the fork remain. -/
theorem exists_typeD_table_coordinates {r : ℕ}
    (ht : TauCeti.HasCartanType C.rootSystem C.rootBase (.D (r + 2))) :
    ∃ (e : Fin (r + 2) ≃ C.rootBase.support) (x : Fin (r + 2) → ℝ),
      let a := fun i ↦ |x i|
      Antitone a ∧ (∀ i, Λ.pairCoroot (e i).val = adjacentD x i) ∧
      (Λ.OutsideFPP ↔ (∃ i : Fin r, 1 < adjacentA a i.castSucc) ∨
        1 < a (Fin.last r).castSucc + a (Fin.last (r + 1))) := by
  obtain ⟨e, x, he, hiff⟩ := Λ.exists_typeD_coroot_coordinates ht
  let pen := (Fin.last r).castSucc
  let last := Fin.last (r + 1)
  have hl : (Fin.last r).succ = last := Fin.ext rfl
  have hchain (i : Fin (r + 1)) : x i.succ ≤ x i.castSucc := by
    have h := Λ.nonneg_pairing (e i.castSucc)
    rw [he, adjacentD, Fin.lastCases_castSucc] at h
    exact sub_nonneg.mp h
  have hp : 0 ≤ x pen + x last := by
    have h := Λ.nonneg_pairing (e (Fin.last (r + 1)))
    rw [he, adjacentD, Fin.lastCases_last] at h
    exact h
  have hf : |x last| ≤ x pen := by
    refine abs_le.mpr ⟨by linarith, ?_⟩
    simpa only [hl] using hchain (Fin.last r)
  have hx : Antitone x := Fin.antitone_iff_succ_le.mpr hchain
  have ha (i : Fin (r + 1)) : |x i.castSucc| = x i.castSucc :=
    abs_of_nonneg ((abs_nonneg _).trans (hf.trans (hx (Fin.castSucc_le_castSucc_iff.mpr
      (Fin.le_last i)))))
  have hfork : (1 < x pen - x last ∨ 1 < x pen + x last) ↔
      1 < |x pen| + |x last| := by
    rw [ha (Fin.last r), abs_eq_max_neg, add_max, lt_max_iff, sub_eq_add_neg, or_comm]
  have hs (i : Fin r) : (i.castSucc : Fin (r + 1)).succ = i.succ.castSucc := Fin.ext rfl
  have hadj (i : Fin r) : adjacentA (fun j : Fin (r + 2) ↦ |x j|) i.castSucc =
      adjacentA x i.castSucc := by
    simp only [adjacentA, hs, ha]
  refine ⟨e, x, Fin.antitone_iff_succ_le.mpr ?_, he, hiff.trans ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hl, ha (Fin.last r)]
      exact hf
    · rw [hs, ha, ha]
      exact hchain j.castSucc
  · have hsplit : (∃ i : Fin (r + 1), 1 < adjacentA x i) ↔
        (∃ i : Fin r, 1 < adjacentA (fun j : Fin (r + 2) ↦ |x j|) i.castSucc) ∨
          1 < x pen - x last := by
      constructor
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.lastCases ?_ (fun j hj ↦ Or.inl ⟨j, (hadj j).symm ▸ hj⟩) i
        intro hi
        exact Or.inr (by simpa only [adjacentA, hl] using hi)
      · rintro (⟨i, hi⟩ | hi)
        · exact ⟨i.castSucc, hadj i ▸ hi⟩
        · exact ⟨Fin.last r, by simpa only [adjacentA, hl] using hi⟩
    rw [hsplit, or_assoc, hfork]

end ClassicalFPP.PositiveCartan.DominantRealParameter
