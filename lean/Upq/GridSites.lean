import Upq.GridSigns

/-! # The four square blocks of variables in the first degree -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

variable (hr : p+q ≤ r) (hs : p+q ≤ s)

theorem sign_pos (i : Index p q) : sign (positiveSite hr hs i) = sign i := by cases i <;> rfl

theorem sign_neg (i : Index p q) : sign (negativeSite hr hs i) = -sign i := by
  cases i <;> simp [negativeSite,sign]

theorem sign_distinct (i : Index p q) : sign i ≠ -sign i := by
  cases i <;> norm_num [sign]

theorem separate (i j : Index p q) : positiveSite hr hs i ≠ negativeSite hr hs j := by
  cases i <;> cases j <;> simp [positiveSite,negativeSite,Fin.ext_iff] <;> omega

theorem pos_order {i j : Index p q} (h : Precedes i j) :
    Precedes (positiveSite hr hs i) (positiveSite hr hs j) := by
  cases i <;> cases j <;> exact h

theorem neg_order {i j : Index p q} (h : Precedes i j) :
    Precedes (negativeSite hr hs i) (negativeSite hr hs j) := by
  rcases i with i|i <;> rcases j with j|j
  · exact Nat.add_le_add_left (show i.val ≤ j.val from h) (s-p)
  · exact h
  · exact h
  · exact Nat.add_le_add_left (show i.val ≤ j.val from h) (r-q)

theorem same_sign_iff {i j : Index p q} (h : sign i = sign j) :
    Precedes i j ∨ Precedes j i := by
  cases i <;> cases j <;> norm_num [Precedes,sign] at * <;> exact le_total _ _

variable {η : Dominant r s}

include hr hs
theorem pos_site (hf : Fits p q η.val) (k : Index r s) (h : 0 < offset p q η k) :
    ∃ t, k = positiveSite hr hs t := by
  cases k with
  | inl i =>
    simp [offset,vacuum] at h
    exact ⟨.inl ⟨i.val,hf.1 i h⟩,rfl⟩
  | inr j =>
    simp [offset,vacuum] at h
    exact ⟨.inr ⟨j.val,hf.2.2.1 j (by linarith)⟩,rfl⟩

theorem neg_site (hf : Fits p q η.val) (k : Index r s) (h : offset p q η k < 0) :
    ∃ t, k = negativeSite hr hs t := by
  cases k with
  | inl i =>
    simp [offset,vacuum] at h
    have hi := hf.2.1 i h
    exact ⟨.inr ⟨i.val-(r-q),by omega⟩,by simp [negativeSite,Fin.ext_iff]; omega⟩
  | inr j =>
    simp [offset,vacuum] at h
    have hj := hf.2.2.2 j (by linarith)
    exact ⟨.inl ⟨j.val-(s-p),by omega⟩,by simp [negativeSite,Fin.ext_iff]; omega⟩

theorem active {f : Poly p q r s} (hf : f ∈ lowest p q η) (hw : Fits p q η.val)
    (i : Index p q) (k : Index r s) (hn : pderiv (i,k) f ≠ 0) :
    ∃ t, sign i = sign t ∧ (k = positiveSite hr hs t ∨ k = negativeSite hr hs t) := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hn
  rw [mem_support_iff,coeff_pderiv] at hm
  have hv := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have he : (m + Finsupp.single (i,k) 1 : Expo p q r s) (i,k) ≠ 0 := by simp
  by_cases h : sign i = sign k
  · obtain ⟨t,rfl⟩ := pos_site hr hs hw k (defining_variable hf hv he h)
    exact ⟨t,h.trans (sign_pos hr hs t),.inl rfl⟩
  · obtain ⟨t,rfl⟩ := neg_site hr hs hw k (dual_variable hf hv he h)
    rw [sign_neg] at h
    exact ⟨t,by cases i <;> cases t <;> norm_num [sign] at *, .inr rfl⟩

end Upq.Oscillator.Grid
end
