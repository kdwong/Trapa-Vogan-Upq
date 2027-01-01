import Upq.GridOmission

/-! # The lengths of the two partitions of a highest weight -/

noncomputable section
open MvPolynomial Finset
namespace Upq.Oscillator.Grid

variable {σ α β : Type}
open Classical


variable {p q r s n k l : ℕ}

/-- For a row of n columns involving k defining and l dual variables
per column, the positive and negative parts have lengths at most k and l. -/
theorem lengths (x : Fin k → Index p q) (y : Fin l → Index p q) (w : Fin n → Index r s)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ a b, x a ≠ y b)
    (hw : Function.Injective w) {f : Poly p q r s} (hf : f ≠ 0)
    (ha : ∀ i j, i < j → (∑ a, move (x a,w i) (x a,w j) f) =
      ∑ b, move (y b,w j) (y b,w i) f)
    (ν : Fin n → ℝ) (he : ∀ m ∈ f.support, ∀ i, ν i =
      (∑ a, (m (x a,w i) : ℝ)) - ∑ b, (m (y b,w i) : ℝ)) :
    (∀ i, 0 < ν i → i.val < k) ∧ (∀ i, ν i < 0 → n-l ≤ i.val) := by
  constructor
  · intro i hi
    by_contra! h
    let t : Fin k → Fin n := fun a ↦ ⟨a.val,by omega⟩
    have ht : Function.Injective t := fun _ _ he ↦ Fin.ext (congrArg (@Fin.val n) he)
    have hlt (a : Fin k) : t a < i := (show a.val < i.val by omega)
    obtain ⟨m,hm,hm'⟩ := omit_column x y (w ∘ t) (w i) hx hxy (hw.comp ht)
      (fun a ↦ hw.ne (hlt a).ne) hf (fun a ↦ ha _ _ (hlt a))
    rw [he m hm i] at hi
    simp only [hm',Nat.cast_zero,sum_const_zero,zero_sub] at hi
    exact (not_lt_of_ge (neg_nonpos.mpr (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))) hi
  · intro i hi
    by_contra! h
    let t : Fin l → Fin n := fun a ↦ ⟨n-l+a.val,by omega⟩
    have ht : Function.Injective t := fun _ _ he ↦ Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val n) he))
    have hlt (a : Fin l) : i < t a := (show i.val < n-l+a.val by omega)
    obtain ⟨m,hm,hm'⟩ := omit_column y x (w ∘ t) (w i) hy (fun a b ↦ (hxy b a).symm)
      (hw.comp ht) (fun a ↦ hw.ne (hlt a).ne') hf (fun a ↦ (ha _ _ (hlt a)).symm)
    rw [he m hm i] at hi
    simp only [hm',Nat.cast_zero,sum_const_zero,sub_zero] at hi
    exact (not_lt_of_ge (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) hi

end Upq.Oscillator.Grid
end
