import Upq.GridColumns

/-! # Highest vectors for a defining block and a contragredient block -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {m n d p q r s : ℕ}
open Classical

def columnField (p q : ℕ) (k l : Index r s) : FieldOp (Slot p q r s) :=
  second p q True k l - second p q False l k

theorem columnField_apply {k l : Index r s} (h : Precedes k l) (f : Poly p q r s) :
    columnField p q k l f = col k l f :=
  (col_decomposition k l (same_row h) f).symm

theorem eigen_mul {σ : Type} (D : FieldOp σ) {f g : MvPolynomial σ ℂ}
    {x y : ℂ} (hf : D f = x • f) (hg : D g = y • g) :
    D (f*g) = (x+y) • (f*g) := by
  rw [Derivation.leibniz,hf,hg,add_smul,smul_eq_mul,smul_eq_mul,
    mul_smul_comm,mul_smul_comm,mul_comm g,add_comm]

theorem row_minor (a : Fin m → Index p q) (b : Fin d → Index p q)
    (e : Fin n → Index r s) (ha : Function.Injective a) (hb : Function.Injective b)
    (he : Function.Injective e) (hp : ∀ i j, sign (a i) = sign (e j))
    (hn : ∀ i j, sign (b i) ≠ sign (e j))
    (w : Fin n → ℝ) (hw : Antitone w) (hi : ∀ i, ∃ k : ℤ, w i = k)
    (hl : ∀ i, 0 < w i → i.val < m) (hr : ∀ i, w i < 0 → n - d ≤ i.val) :
    ∃ f : Poly p q r s, f ≠ 0 ∧
      euler p q r s f = ((∑ i, |w i| : ℝ) : ℂ) • f ∧
      (∀ i j, i ≤ j → columnField p q (e i) (e j) f =
        (if i = j then (w i : ℂ) else 0) • f) ∧
      (∀ k l, (∀ i, k ≠ e i) → (∀ i, l ≠ e i) → columnField p q k l f = 0) := by
  obtain ⟨f,hf,df,ef,zf⟩ := block_minor a e True ha he
    (fun i j ↦ iff_true_intro (hp i j)) w hw hi hl
  obtain ⟨g,hg,dg,eg,zg⟩ := block_minor b (e ∘ Fin.rev) False hb (he.comp Fin.rev_injective)
    (fun i j ↦ iff_false_intro (hn i j.rev)) (fun i ↦ -w i.rev)
    (fun i j hij ↦ neg_le_neg (hw (by simpa using hij)))
    (fun i ↦ by obtain ⟨k,hk⟩ := hi i.rev; exact ⟨-k,by simp [hk]⟩) (fun i h ↦ by
      have H := hr i.rev (neg_pos.mp h)
      rw [Fin.val_rev] at H
      omega)
  refine ⟨f*g,mul_ne_zero hf hg,?_,?_,?_⟩
  · rw [eigen_mul _ df dg,← Complex.ofReal_add]
    have H := Equiv.sum_comp (Fin.revPerm (n := n)) (fun i ↦ max (-w i) 0)
    simp only [Fin.revPerm_apply] at H
    rw [H,← sum_add_distrib]
    congr 2
    exact sum_congr rfl fun i _ ↦ by
      rcases le_total (w i) 0 with h|h <;> simp [h,abs_of_nonpos,abs_of_nonneg]
  · intro i j hij
    have hz := zf (second p q False (e j) (e i)) (by
      intro u v; simp [second_X,hp u j])
    have hz' := zg (second p q True (e i) (e j)) (by
      intro u v; simp [second_X,hn u i])
    have eg' := eg j.rev i.rev (by simpa using hij)
    simp only [Function.comp_apply,Fin.rev_rev,Fin.rev_inj] at eg'
    have hf' : columnField p q (e i) (e j) f = _ :=
      (sub_eq_self.mpr hz).trans (ef i j hij)
    have hg' : columnField p q (e i) (e j) g =
        (-(if j = i then ((max (-w j) 0 : ℝ) : ℂ) else 0)) • g := by
      rw [columnField,Derivation.sub_apply,hz',eg',zero_sub,neg_smul]
    rw [eigen_mul _ hf' hg']
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,if_pos rfl,← Complex.ofReal_neg,← Complex.ofReal_add]
      congr 2
      rcases le_total (w i) 0 with h|h <;> simp [h]
    · simp [h,Ne.symm h]
  · intro k l hk hl
    have z (u : Index p q) (i : Fin n) : columnField p q k l (X (u,e i)) = 0 := by
      simp [columnField,Derivation.sub_apply,second_X,Ne.symm (hk i),Ne.symm (hl i)]
    rw [Derivation.leibniz,zf _ (fun i j ↦ z (a i) j),zg _ (fun i j ↦ z (b i) j.rev)]
    simp

end Upq.Oscillator.Grid
end
