import Upq.GridMinors

/-! # The defining column action on a rectangular block -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {m n d p q r s : ℕ}
open Classical
open Upq.Aq.Two

theorem pos_part (w : Fin n → ℝ) (ha : Antitone w) (hi : ∀ i, ∃ k : ℤ, w i = k)
    (hl : ∀ i, 0 < w i → i.val < m) :
    ∃ t : Part m n, ∀ i : Fin n, (t.f i : ℝ) = max (w i) 0 := by
  choose u hu using hi
  let v := fun i : ℕ ↦ if h : i < n then max (u ⟨i,h⟩) 0 else 0
  have hv (i : ℕ) : 0 ≤ v i := by unfold v; split; exact le_max_right _ _; exact le_rfl
  have e (i : Fin n) : (v i : ℝ) = max (w i) 0 := by simp [v,hu i]
  refine ⟨⟨v,hv,?_,?_⟩,e⟩
  · intro i j hij
    by_cases hj : j < n
    · have H := max_le_max (ha (show (⟨i,lt_of_le_of_lt hij hj⟩ : Fin n) ≤
        ⟨j,hj⟩ from hij)) (le_refl (0:ℝ))
      rw [← e,← e] at H
      exact_mod_cast H
    · simpa [v,hj] using hv i
  intro i h
  by_cases h' : i < n
  · have he := le_of_not_gt (mt (hl ⟨i,h'⟩) (not_lt.mpr (h.resolve_right (not_le.mpr h'))))
    have H := (e ⟨i,h'⟩).trans (max_eq_right he)
    exact_mod_cast H
  · simp [v,h']

theorem block_minor (a : Fin m → Index p q) (b : Fin n → Index r s) (t : Prop)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (ht : ∀ i j, sign (a i) = sign (b j) ↔ t)
    (w : Fin n → ℝ) (hw : Antitone w) (hi : ∀ i, ∃ k : ℤ, w i = k)
    (hl : ∀ i, 0 < w i → i.val < m) :
    ∃ f : Poly p q r s, f ≠ 0 ∧
      euler p q r s f = ((∑ i, max (w i) 0 : ℝ) : ℂ) • f ∧
      (∀ i j, i ≤ j → second p q t (b i) (b j) f =
        (if i = j then (max (w i) 0 : ℝ) else 0 : ℂ) • f) ∧
      (∀ D : FieldOp (Slot p q r s), (∀ u v, D (X (a u,b v)) = 0) → D f = 0) := by
  let z := Prod.map a b
  obtain ⟨v,hv⟩ := pos_part w hw hi hl
  obtain ⟨f,hf,hz,hc⟩ := minors z (ha.prodMap hb) v
  have he (i j : Fin n) (h : i ≤ j) : second p q t (b i) (b j) f =
      (if i = j then (max (w i) 0 : ℝ) else 0 : ℂ) • f := by
    convert hc (second p q t (b i) (b j)) i j h (by
      intro u v
      simp [z,second_X,hb.eq_iff,ht u i]) using 2
    split <;> simp_all only [← hv,Complex.ofReal_intCast]
  refine ⟨f,hf,?_,he,hz⟩
  have H := hz (euler p q r s - ∑ i : Fin n, second p q t (b i) (b i)) (by
    intro u v
    simp only [z,Prod.map_apply,Derivation.sub_apply,euler_X,fields_sum]
    rw [sum_eq_single v]
    · simp [second_X,ht u v]
    · intro i _ h
      simp [second_X,hb.eq_iff,Ne.symm h]
    · simp)
  rw [Derivation.sub_apply,fields_sum,sub_eq_zero] at H
  rw [H,Complex.ofReal_sum,Finset.sum_smul]
  exact sum_congr rfl fun i _ ↦ (he i i le_rfl).trans (by rw [if_pos rfl])

end Upq.Oscillator.Grid
end
