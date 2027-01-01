import Upq.GridRowMinors

/-! # Existence in the first possible degree for every allowed target weight -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

theorem lowest_ne_bot {η : Dominant r s} (h : Fits p q η.val) :
    lowest p q η ≠ ⊥ := by
  obtain ⟨ht,hb,it,ib⟩ := η.property
  obtain ⟨hu,hv,hw,hz⟩ := h
  obtain ⟨f,hf,df,ef,zf⟩ := row_minor (p := p) (q := q) (r := r) (s := s)
    Sum.inl Sum.inr Sum.inl Sum.inl_injective Sum.inr_injective Sum.inl_injective
    (fun _ _ ↦ rfl) (by intros; norm_num [sign]) _ ht it hu hv
  let w := fun j ↦ η.val.bottom j - ((q:ℝ)-p)
  obtain ⟨g,hg,dg,eg,zg⟩ := row_minor (p := p) (q := q) (r := r) (s := s)
    Sum.inr Sum.inl Sum.inr Sum.inr_injective Sum.inl_injective Sum.inr_injective
    (fun _ _ ↦ rfl) (by intros; norm_num [sign]) w
    (fun _ _ h ↦ sub_le_sub_right (hb h) _) (by
      intro j
      obtain ⟨l,he⟩ := ib j
      exact ⟨l-(q-p : ℤ),by simp [w,he]⟩)
    (fun i h ↦ hw i (sub_pos.mp h)) (fun i h ↦ hz i (sub_neg.mp h))
  refine (Submodule.ne_bot_iff _).mpr ⟨f*g,⟨?_,?_⟩,mul_ne_zero hf hg⟩
  · rw [eigen_mul _ df dg,degree_eq]
    simp [w]
  intro k l hk
  rw [← columnField_apply hk,Derivation.leibniz]
  cases k with
  | inl i =>
    cases l with
    | inl j =>
      rw [ef i j hk,zg _ _ (by simp) (by simp),smul_zero,zero_add,smul_eq_mul,
        mul_smul_comm,mul_comm g]
      simp [offset,vacuum]
    | inr j => exact False.elim hk
  | inr i =>
    cases l with
    | inl j => exact False.elim hk
    | inr j =>
      rw [eg i j hk,zf _ _ (by simp) (by simp),smul_zero,add_zero,smul_eq_mul,mul_smul_comm]
      simp [offset,vacuum,w]

end Upq.Oscillator.Grid
end
