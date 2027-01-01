import Upq.Aq.ThetaLine

/-! # The positive roots for the triangular coefficient -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Vogan.Data
variable {p q : ℕ} (D : Data p q)

/-- The lower matrix units must act by zero on evaluation.
The parabolic is lower triangular on blocks and the real Borel
is upper triangular within each block. -/
def key (v : D.Index) : Fin D.length ×ₗ ℕᵒᵈ := toLex (v.1,OrderDual.toDual v.2.val)

theorem key_injective : Function.Injective D.key := by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  obtain rfl : k = l := congrArg (fun x ↦ (ofLex x).1) h
  have ht := congrArg (fun x : Fin D.length ×ₗ ℕᵒᵈ ↦ OrderDual.ofDual (ofLex x).2) h
  exact congrArg (Sigma.mk k) (Fin.ext ht)

def Ordered (e : Fin (p+q) ≃ D.Index) := StrictMono (D.key ∘ e)

theorem ordered_basis (u : Fin (p+q) ≃ D.Index) :
    ∃ σ : Equiv.Perm (Fin (p+q)), D.Ordered (σ.trans u) := by
  refine ⟨Tuple.sort (D.key ∘ u),?_⟩
  exact (Tuple.monotone_sort (D.key ∘ u)).strictMono_of_injective
    ((D.key_injective.comp u.injective).comp (Equiv.injective _))

variable {D} {e : Fin (p+q) ≃ D.Index}

theorem Ordered.lower (h : D.Ordered e) {i j : Fin (p+q)} (hij : j < i) :
    (e j).1 < (e i).1 ∨ (e j).1 = (e i).1 ∧ (e i).2.val < (e j).2.val :=
  Prod.Lex.lt_iff.mp (h hij)

private def imbalance {α : Type} [LinearOrder α] (x y : α) : ℝ :=
  (if x < y then 1 else 0) - (if y < x then 1 else 0)

private theorem sum_imbalance {n : ℕ} (i : Fin n) :
    ∑ j, imbalance i j = 2 * rho n i := by
  rw [show (∑ j, imbalance i j) =
    (∑ j : Fin n, if i < j then (1:ℝ) else 0) - ∑ j : Fin n, if j < i then (1:ℝ) else 0
    from sum_sub_distrib _ _]
  rw [sum_boole,sum_boole,show (univ.filter fun j ↦ i < j) = Ioi i by ext; simp,
    show (univ.filter fun j ↦ j < i) = Iio i by ext; simp,Fin.card_Ioi,Fin.card_Iio]
  rw [Nat.cast_sub (by omega),Nat.cast_sub (show 1 ≤ n from Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)),rho]
  push_cast
  ring

private theorem sum_key (v : D.Index) :
    ∑ w : D.Index, imbalance (D.key v) (D.key w) =
      - (D.trace v.1 : ℝ) - 2 * rho _ v.2 := by
  let b (k : Fin D.length) := (if k < v.1 then (D.r k : ℝ) + D.s k else 0) -
    (if v.1 < k then (D.r k : ℝ) + D.s k else 0)
  have he : (D.trace v.1 : ℝ) = ∑ k, b k := by
    simp [trace,b,sum_sub_distrib]
  rw [he,Fintype.sum_sigma,← sum_neg_distrib]
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq v.1 (fun _ ↦ 2 * rho _ v.2)]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hk : v.1 = k
  · subst k
    have ht (j) : imbalance (D.key v) (D.key ⟨v.1,j⟩) = -imbalance v.2 j := by
      simp only [imbalance,key,Prod.Lex.lt_iff,ofLex_toLex,lt_self_iff_false,
        false_or,true_and,OrderDual.toDual_lt_toDual,Fin.lt_def]
      ring
    simp [ht,sum_neg_distrib,sum_imbalance,b]
  rcases lt_or_gt_of_ne hk with h|h
  · have ht (j) : D.key v < D.key ⟨k,j⟩ := Prod.Lex.left _ _ h
    simp [b,imbalance,h,h.not_gt,h.ne,ht,(ht _).not_gt]
  have ht (j) : D.key ⟨k,j⟩ < D.key v := Prod.Lex.left _ _ h
  simp [b,imbalance,h,h.not_gt,h.ne',ht,(ht _).not_gt]

theorem Ordered.diagonal (h : D.Ordered e) (c : Chamber) (i : Fin (p+q)) :
    D.differential c (e i) + D.trace (e i).1 =
      D.lambda (e i).1 + c.apply (D.radial (e i)) - rho (p+q) i := by
  have he := sum_key (e i)
  rw [← Equiv.sum_comp e (fun w ↦ imbalance (D.key (e i)) (D.key w))] at he
  have hf (j) : imbalance (D.key (e i)) (D.key (e j)) = imbalance i j := by
    change imbalance ((D.key ∘ e) i) ((D.key ∘ e) j) = _
    have hm : StrictMono (D.key ∘ e) := h
    simp only [imbalance,hm.lt_iff_lt]
  simp only [hf,sum_imbalance] at he
  unfold lambda differential
  linarith

end Upq.Aq.Vogan.Data
end
