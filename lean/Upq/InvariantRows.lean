import Upq.Descent

/-! # Section 4. Reaching the required range

For the forward implication in Corollary 4.3 one can use a third lift
in place of the last interchange and determinant twist. Only the lowest
type and one prescribed negative square need to be retained. -/

noncomputable section
open ClassicalFPP
namespace Upq

variable {p q r s : ℕ}

def TopConstant (τ : UnitaryWeight p q) (a : ℤ) : Prop := ∀ i, τ.top i = a

namespace InvariantRows

def FirstBounds (a B : ℤ) (μ : UnitaryWeight p q) : Prop :=
  (∀ i, (p : ℝ) - q - B ≤ μ.top i - a) ∧ (∀ j, (a : ℝ) - B ≤ μ.bottom j)

def SecondBounds (B : ℤ) (μ : UnitaryWeight p q) : Prop :=
  (∀ i, 0 ≤ μ.top i) ∧ (∀ j, -(B : ℝ) ≤ μ.bottom j)

def ThirdBounds (B C : ℤ) (μ : UnitaryWeight p q) : Prop :=
  (∀ i, -((B : ℝ) + C) ≤ μ.top i ∧ μ.top i ≤ C) ∧ (∀ j, μ.bottom j = -(B : ℝ))

theorem choose_first (a : ℤ) (τ μ : UnitaryWeight p q) :
    ∃ B : ℤ, 0 ≤ (B : ℝ) ∧ (p : ℝ) - q ≤ B ∧ FirstBounds a B τ ∧ FirstBounds a B μ := by
  obtain ⟨u, hu⟩ := Finite.exists_le (fun i ↦ max ((p : ℝ) - q - (τ.top i - a))
    ((p : ℝ) - q - (μ.top i - a)))
  obtain ⟨v, hv⟩ := Finite.exists_le (fun j ↦ max ((a : ℝ) - τ.bottom j) ((a : ℝ) - μ.bottom j))
  obtain ⟨B, hB⟩ := exists_int_gt (max (max u v) (max 0 ((p : ℝ) - q)))
  simp only [max_le_iff] at hu hv
  simp only [max_lt_iff] at hB
  refine ⟨B, hB.2.1.le, hB.2.2.le, ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · linarith [(hu i).1]
  · linarith [(hv j).1]
  · linarith [(hu i).2]
  · linarith [(hv j).2]

theorem first_cut {τ : UnitaryWeight p q} {a B : ℤ}
    (ht : TopConstant τ a) (h : FirstBounds a B τ) :
    Separates τ Finset.univ a (a - B) := by
  constructor
  · rintro (i | j) _
    · exact (ht i).symm.le
    · simpa only [entry_bottom, vacuum, Int.cast_sub] using h.2 j
  · simp

theorem first_lift (r s : ℕ) {μ : UnitaryWeight p q} {a B : ℤ}
    (hd : (p : ℝ) - q ≤ B) (h : FirstBounds a B μ) :
    SecondBounds B (phi r s a (a - B) μ) := by
  constructor
  · intro i
    simp only [phi, splice, attachEnds, Int.cast_sub]
    split
    · exact le_max_right _ _
    · split
      · exact le_min (sub_nonneg.mpr (h.2 _)) le_rfl
      · exact le_rfl
  · intro j
    simp only [phi, splice, attachEnds, Int.cast_sub]
    split
    · apply le_sub_iff_add_le.mpr
      exact le_trans (by linarith) (le_max_right _ _)
    · split
      · apply le_sub_iff_add_le.mpr
        exact le_min (by rw [add_comm, ← sub_eq_add_neg]; exact h.1 _) (by linarith)
      · linarith

theorem first_zero (r s : ℕ) {τ : UnitaryWeight p q} {a B : ℤ}
    (ht : TopConstant τ a) (h : FirstBounds a B τ) :
    TopConstant (phi r s a (a - B) τ) 0 := by
  intro i
  simp only [phi, splice, attachEnds, Int.cast_sub, Int.cast_zero]
  split
  · simp [ht _]
  · split
    · exact min_eq_right (sub_nonneg.mpr (h.2 _))
    · rfl

def Below (C : ℤ) (μ : UnitaryWeight p q) : Prop := ∀ i, entry μ i ≤ C

theorem choose_second (τ μ : UnitaryWeight p q) :
    ∃ C : ℤ, 0 ≤ (C : ℝ) ∧ Below C τ ∧ Below C μ := by
  obtain ⟨u, hu⟩ := Finite.exists_le (fun i ↦ max (entry τ i) (entry μ i))
  obtain ⟨C, hC⟩ := exists_int_gt (max 0 u)
  simp only [max_le_iff] at hu
  simp only [max_lt_iff] at hC
  exact ⟨C, hC.1.le, fun i ↦ (hu i).1.trans hC.2.le, fun i ↦ (hu i).2.trans hC.2.le⟩

theorem second_cut {τ : UnitaryWeight p q} {C : ℤ} (ht : TopConstant τ 0) (h : Below C τ) :
    Separates τ ∅ 0 C := by
  refine ⟨by simp, ?_⟩
  rintro (i | j) _
  · exact (ht i).le
  · exact h (.inr j)

theorem second_lift (r s : ℕ) {μ : UnitaryWeight p q} {B C : ℤ}
    (hD : (p : ℤ) - q = B) (hB : 0 ≤ (B : ℝ)) (hC : 0 ≤ (C : ℝ))
    (h : SecondBounds B μ) (hu : Below C μ) :
    ThirdBounds B C (phi r s 0 C μ) := by
  have hd : (p : ℝ) - q = B := by exact_mod_cast hD
  constructor
  · intro i
    simp only [phi, splice, attachEnds, Int.cast_zero, sub_zero]
    split
    · rename_i hi
      let k : Fin p := ⟨i.val, hi⟩
      rw [max_eq_left (h.1 _)]
      exact ⟨by linarith [h.1 k], hu (.inl k)⟩
    · split
      · rename_i hi
        let k : Fin q := ⟨i.val - (r - q), by omega⟩
        have hk : μ.bottom k ≤ C := hu (.inr k)
        rw [min_eq_left (sub_nonpos.mpr hk)]
        constructor <;> linarith [h.2 k]
      · constructor <;> linarith
  · intro j
    simp only [phi, splice, attachEnds, hd, Int.cast_zero, sub_zero]
    split
    · have hbot (k : Fin q) : μ.bottom k ≤ C := hu (.inr k)
      rw [max_eq_right (sub_nonpos.mpr (hbot _)), zero_sub]
    · split
      · rw [min_eq_right (h.1 _), zero_sub]
      · rw [zero_sub]

theorem third_cut {τ : UnitaryWeight p q} {B C : ℤ} (ht : ThirdBounds B C τ) :
    Separates τ ∅ C (-B) := by
  refine ⟨by simp, ?_⟩
  rintro (i | j) _
  · exact (ht.1 i).2
  · simpa only [entry_bottom, vacuum, Int.cast_neg] using (ht.2 j).le

theorem third_lift {μ : UnitaryWeight p q} {B C : ℤ}
    (hD : (p : ℤ) - q = -C) (hd : (r : ℤ) - s = C - -B)
    (hB : 0 ≤ (B : ℝ)) (hC : 0 ≤ (C : ℝ)) (h : ThirdBounds B C μ) :
    TopConstant (phi r s C (-B) μ) 0 ∧ s ≤ r ∧
      ∀ j, |(phi r s C (-B) μ).bottom j| ≤ (r : ℝ) - s := by
  have hd₁ : (p : ℝ) - q = -C := by exact_mod_cast hD
  have hd₂ : (r : ℝ) - s = C - -(B : ℝ) := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [phi, splice, attachEnds, Int.cast_neg, Int.cast_zero]
    split
    · exact max_eq_right (sub_nonpos.mpr (h.1 _).2)
    · split
      · simp [h.2 _]
      · rfl
  · exact_mod_cast (show (s : ℝ) ≤ r by linarith)
  · intro j
    simp only [phi, splice, attachEnds, hd₁, hd₂, Int.cast_neg, abs_le]
    split
    · simp only [h.2 _, sub_self, max_self]
      constructor <;> linarith
    · split
      · let i : Fin p := ⟨j.val - (s - p), by omega⟩
        rw [min_eq_left (sub_nonpos.mpr (h.1 i).2)]
        constructor <;> linarith [(h.1 i).1, (h.1 i).2]
      · constructor <;> linarith

end InvariantRows
end Upq
