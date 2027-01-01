import Upq.Aq.SplitRoots

/-! # The compact degree at the centralizer of the compact torus -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Vogan.Data
variable {p q m n : ℕ} {D : Data p q}

private theorem square (n : ℕ) : n*n = n + 2 * n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

private theorem row_degree_count (f : Fin m → Fin n) (s : Fin n → ℕ)
    (hs : ∀ k, (univ.filter (fun i ↦ f i = k)).card = s k) :
    m.choose 2 =
      (univ.filter (fun a : Fin m × Fin m ↦ f a.2 < f a.1)).card + ∑ k, (s k).choose 2 := by
  have h (a b : Fin m) :
      (1 : ℕ) = (if f b < f a then 1 else 0) + (if f a < f b then 1 else 0) +
        (if f b = f a then 1 else 0) := by
    split_ifs <;> omega
  have ht := sum_congr (s₁ := univ) (s₂ := univ) rfl fun a _ ↦
    sum_congr (s₁ := univ) (s₂ := univ) rfl fun b _ ↦ h a b
  have eq : (∑ a, ∑ b, if f b = f a then (1 : ℕ) else 0) =
      m + 2 * ∑ k, (s k).choose 2 := by
    simp only [sum_boole,Nat.cast_id,hs]
    rw [← sum_fiberwise' univ f s]
    simp only [sum_const,smul_eq_mul,hs,square,sum_add_distrib,Blocks.size_sum _ _ hs,mul_sum]
  simp only [sum_add_distrib,eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at ht
  rw [sum_comm (f := fun a b ↦ if f a < f b then (1 : ℕ) else 0)] at ht
  rw [card_filter,Fintype.sum_prod_type]
  rw [square m] at ht
  dsimp only
  omega

/-- Each refined unitary factor has at most one compact coordinate
in each row. Thus the refined compact radical has the degree of a Borel. -/
theorem Standard.refined_degree (h : D.Standard) :
    p.choose 2 + q.choose 2 = D.degree + ∑ k, ((D.r k).choose 2 + (D.s k).choose 2) := by
  rw [row_degree_count D.top D.r h.rows,row_degree_count D.bottom D.s h.columns,sum_add_distrib]
  unfold degree UnitaryBlockDatum.inductionDegree
  simp only [layout]
  ac_rfl

end Upq.Aq.Vogan.Data
end
