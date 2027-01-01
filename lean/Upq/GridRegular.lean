import Upq.GridPoint

/-! # The joint upper triangular equations at the four identity matrices -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

theorem affine_first (r s : ℕ) (t : Prop) (i j : Index p q) :
    Affine (first r s t i j) := by
  rintro k ⟨u,v⟩
  rw [first_X]
  split
  · by_cases h : (i,v) = k
    · exact ⟨1,by simp [← h]⟩
    · exact ⟨0,by simp [h]⟩
  · exact ⟨0,by simp⟩

theorem affine_second (p q : ℕ) (t : Prop) (k l : Index r s) :
    Affine (second p q t k l) := by
  rintro i ⟨u,v⟩
  rw [second_X]
  split
  · by_cases h : (u,k) = i
    · exact ⟨1,by simp [← h]⟩
    · exact ⟨0,by simp [h]⟩
  · exact ⟨0,by simp⟩

theorem Affine.sub {σ : Type} {D E : FieldOp σ} (hd : Affine D) (he : Affine E) :
    Affine (D-E) := by
  intro i j
  obtain ⟨a,ha⟩ := hd i j
  obtain ⟨b,hb⟩ := he i j
  exact ⟨a-b,by rw [Derivation.sub_apply,map_sub,ha,hb,sub_smul]⟩

variable {a b : ℤ} {f : Poly p q r s} {μ ν : Dominant p q} {η : Dominant r s}

theorem upper_first (h : f ∈ highest (plus p q r s a b) μ)
    (i j : Index p q) (e : Precedes i j) :
    first r s True i j f = (if i = j then
      ((entry μ.val i - entry (vacuum p q a b) i : ℝ) : ℂ) else 0) • f := by
  have he := h i j e
  rw [plus_apply,scalar] at he
  split_ifs at he ⊢
  · rw [Complex.ofReal_sub,sub_smul]
    exact eq_sub_of_add_eq he
  · simpa using he

theorem upper_last (h : f ∈ highest (minus p q r s) ν)
    (i j : Index p q) (e : Precedes i j) :
    first r s False j i f = -(if i = j then (entry ν.val i : ℂ) else 0) • f := by
  rw [neg_smul,← h _ _ e,minus_apply,neg_neg]

theorem regular (hr : p+q ≤ r) (hs : p+q ≤ s) (hw : Fits p q η.val)
    (hf : f ∈ lowest p q η) (hu : f ∈ highest (plus p q r s a b) μ)
    (hv : f ∈ highest (minus p q r s) ν) : RegularAt (point hr hs) f := by
  rintro g h ⟨i,k⟩
  by_cases h₀ : pderiv (i,k) f = 0
  · exact h _ (Affine.partial _) ⟨0,by rw [h₀,zero_smul]⟩
  have H (j l : Index r s) (he : Precedes j l) : eval (point hr hs) (col j l g) = 0 := by
    rw [col_decomposition _ _ (same_row he),← Derivation.sub_apply]
    refine h _ ((affine_second _ _ _ _ _).sub (affine_second _ _ _ _ _))
      ⟨if j = l then (offset p q η j : ℂ) else 0,?_⟩
    rw [Derivation.sub_apply,← col_decomposition _ _ (same_row he)]
    exact hf.2 j l he
  obtain ⟨t,he,rfl|rfl⟩ := active hr hs hf hw i k h₀
  · rcases same_sign_iff he with hit|hti
    · rw [← col_pos hr hs i t he]
      exact H _ _ (pos_order hr hs hit)
    · rw [← first_pos hr hs t i]
      exact h _ (affine_first _ _ _ _ _) ⟨_,upper_first hu t i hti⟩
  · rcases same_sign_iff he with hit|hti
    · rw [← first_neg hr hs t i]
      exact h _ (affine_first _ _ _ _ _) ⟨_,upper_last hv i t hit⟩
    · have h' := H _ _ (neg_order hr hs hti)
      rwa [col_neg _ _ _ _ he.symm,neg_eq_zero] at h'

end Upq.Oscillator.Grid
end
