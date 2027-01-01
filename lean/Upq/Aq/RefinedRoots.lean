import Upq.Aq.CuspidalParameter

/-! # The two normalizations at the centralizer of the compact torus -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Vogan.Data
variable {p q : ℕ} (D : Data p q)

private def contribution {α : Type} [LinearOrder α] (x y : α) : ℤ :=
  (if y < x then 1 else 0) - (if x < y then 1 else 0)

/-- Twice the half-sum of the roots in the refined radical. -/
def refinedTrace (v : D.Index) : ℤ :=
  ∑ w : D.Index, contribution (D.cell v) (D.cell w)

/-- The same sum taken in the initial quasisplit Levi. -/
def innerTrace (v : D.Index) : ℤ :=
  ∑ w : D.Index, if v.1 = w.1 then contribution (D.cell v) (D.cell w) else 0

theorem refined_trace (v : D.Index) :
    D.refinedTrace v = D.trace v.1 + D.innerTrace v := by
  have h : D.trace v.1 = ∑ w : D.Index, contribution v.1 w.1 := by
    rw [trace,Fintype.sum_sigma,← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k < v.1 <;> by_cases hv : v.1 < k <;> simp [contribution,hk,hv]
  rw [h,refinedTrace,innerTrace,← sum_add_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  rcases lt_trichotomy v.1 w.1 with hl|hl|hl
  · have hc : D.cell v < D.cell w := Prod.Lex.left _ _ hl
    simp [contribution,hl,hl.not_gt,hl.ne,hc,hc.not_gt]
  · simp [contribution,hl]
  have hc : D.cell w < D.cell v := Prod.Lex.left _ _ hl
  simp [contribution,hl,hl.not_gt,hl.ne',hc,hc.not_gt]

/-- The differential at the common refinement is independent of
the order in which the half-sums are subtracted. -/
def adjusted (v : D.Index) := D.gamma v - (D.refinedTrace v : ℝ)/2

theorem adjusted_eq (v : D.Index) :
    D.adjusted v = D.innerGamma v - (D.innerTrace v : ℝ)/2 := by
  rw [adjusted,D.refined_trace,Int.cast_add,gamma,innerGamma,lambda]
  ring

private theorem trace_reflect (v : D.Index) :
    D.innerTrace (D.reflect v) = D.innerTrace v := by
  have h : D.cell v = D.cell (D.reflect v) := (D.same_cell _ _).mpr (.inr rfl)
  unfold innerTrace
  rw [← h]
  rfl

theorem adjusted_pair (v : D.Index) :
    D.adjusted v + D.adjusted (D.reflect v) =
      ((D.angular v.1 - D.innerTrace v : ℤ) : ℝ) ∧
    D.adjusted v - D.adjusted (D.reflect v) = -2 * D.radial v := by
  rw [D.adjusted_eq,D.adjusted_eq,innerGamma,innerGamma,D.reflected,D.trace_reflect]
  change D.central v.1 - _ - _ + (D.central v.1 - _ - _) = _ ∧
    D.central v.1 - _ - _ - (D.central v.1 - _ - _) = _
  rw [central,Int.cast_sub]
  constructor <;> ring

variable {D}

/-- In the inner Borel all split coordinates are in the closed
negative chamber. In particular the opposite Borel has type L. -/
theorem Standard.inner_order (h : D.Standard) (k) :
    Monotone (fun i ↦ D.innerGamma ⟨k,i⟩) := by
  intro i j hij
  apply sub_le_sub_left
  change D.radial ⟨k,j⟩ ≤ D.radial ⟨k,i⟩
  have hn (x) : 0 ≤ D.t k x / 2 := div_nonneg (h.nonnegative k x) (by norm_num)
  have ha {a b} (hab : a ≤ b) : D.t k b / 2 ≤ D.t k a / 2 :=
    div_le_div_of_nonneg_right (h.chamber k hab) (by norm_num)
  simp only [radial]
  have hb := Nat.sub_le_sub_left (show i.val ≤ j.val from hij) (D.r k + D.s k - 1)
  split_ifs <;> first
    | exact ha hij
    | apply neg_le_neg; apply ha; exact hb
    | exact neg_nonpos.mpr (hn _)
    | exact hn _
    | exact (neg_nonpos.mpr (hn _)).trans (hn _)
    | exact le_rfl
    | omega

/-- A fixed line is the middle direction of an odd block. The
remaining lines in that block form pairs of equal compact weight. -/
theorem Standard.adjusted_fixed (h : D.Standard) (v : D.Index) (hv : D.reflect v = v) :
    D.adjusted v = ((D.a v.1 - min (D.r v.1) (D.s v.1) : ℤ) : ℝ) := by
  rcases v with ⟨k,i⟩
  have hv' := congrArg (fun x : D.Index ↦ x.2.val) hv
  change i.rev.val = i.val at hv'
  rw [Fin.val_rev] at hv'
  have hs := h.sizes k
  have hr := h.unpaired k (by omega)
  have hc (j : Fin (D.r k + D.s k)) :
      contribution (D.cell ⟨k,i⟩) (D.cell ⟨k,j⟩) =
        1 - (if j = i then 1 else 0) := by
    by_cases hj : j = i
    · subst j; simp [contribution]
    have ht : D.cell ⟨k,j⟩ < D.cell ⟨k,i⟩ :=
      Prod.Lex.right _ (show min j.val j.rev.val < min i.val i.rev.val by
        simp only [Fin.val_rev]; omega)
    simp [contribution,hj,ht,ht.not_gt]
  have ht : D.innerTrace ⟨k,i⟩ = 2 * (min (D.r k) (D.s k) : ℕ) := by
    rw [innerTrace,Fintype.sum_sigma,sum_eq_single k]
    · simp only [ite_true,hc,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_one,sum_ite_eq',mem_univ]
      omega
    · exact fun l _ hl ↦ sum_eq_zero fun _ _ ↦ if_neg (Ne.symm hl)
    simp
  have hz := D.reflected ⟨k,i⟩
  rw [hv] at hz
  rw [adjusted_eq,innerGamma,ht]
  simp only [central,angular,hr,Int.cast_sub,Int.cast_add]
  push_cast
  linarith

end Upq.Aq.Vogan.Data
end
