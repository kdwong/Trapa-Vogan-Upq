import Upq.Aq.Weave

/-! # Cancellation in the remaining orientation of the two middle slots -/

noncomputable section
open Finset Equiv
namespace Upq.Aq.Pf
open Angular
variable {q n : ℕ} {I J U V : Columns} {c d : Column}
  {D S T : Rows} {t a b : ℤ} {α β γ : Type}
open scoped Classical
variable {s v : Table q} {m : Multiset ℤ}
variable {Z W : Angular.Row → ℂ} {B : ℤ → ℤ → ℂ}
variable {i j k : Fin q} {g h : Pos q}

theorem Active.distinct (h : Active m a i (.inl j) (.inr k) s) : Distinct i j k := by
  constructor
  · rintro rfl; exact h.lt.ne h.2.2.1
  · rintro rfl; exact h.gt.ne' h.2.2.2
  rintro rfl
  exact (h.rise j).ne (h.2.2.1.trans h.2.2.2.symm)

theorem Active.weave (h : Active m a i (.inl j) (.inr k) s) :
    Active m a i (.inl j) (.inr k) (s ∘ Pf.weave i j k) := by
  have d := h.distinct
  have hj : (upperAt s j).1 = a := h.2.2.1
  have hk : (lowerAt s k).1 = a := h.2.2.2
  have hk' := (h.rise k).trans_eq hk
  have hj' := hj.symm.trans_lt (h.rise j)
  refine ⟨⟨(d.weave_left (hj.trans hk.symm)).trans h.1.1,?_⟩,?_,?_,?_⟩
  · intro r
    by_cases hi : r = i
    · subst r; simpa [upperAt,lowerAt,d.L,d.R,d.ij,d.ik] using hk'.trans hj'
    by_cases h₁ : r = j
    · subst r; simpa [upperAt,lowerAt,d.L,d.R,d.jk] using hk.trans_lt h.gt
    by_cases h₂ : r = k
    · subst r; simpa [upperAt,lowerAt,d.L,d.R,d.jk.symm] using h.lt.trans_eq hj.symm
    rw [(d.same r hi h₁ h₂).1,(d.same r hi h₁ h₂).2]
    exact h.rise _
  · simpa [Bypass,Pass,upperAt,lowerAt,d.L,d.R,d.ij,d.ik] using
      And.intro hk' (show a+1 ≤ (lowerAt s j).1 by omega)
  · simpa only [Function.comp_apply,d.L,if_true] using h.2.2.2
  simpa only [Function.comp_apply,d.R,if_true] using h.2.2.1

theorem Distinct.route (d : Distinct i j k) (sym : ∀ x y, B x y = B y x) (s : Table q) :
    Pf.route W B i (.inl j) (.inr k) (s ∘ weave i j k) =
    Pf.route W B i (.inl j) (.inr k) s := by
  have hj : j ∈ univ.erase i := by simp [d.ij.symm]
  have hk : k ∈ (univ.erase i).erase j := by simp [d.ik.symm,d.jk.symm]
  have he : (∏ r ∈ ((univ.erase i).erase j).erase k, factor W (s ∘ weave i j k) r) =
      ∏ r ∈ ((univ.erase i).erase j).erase k, factor W s r := by
    apply prod_congr rfl
    intro r hr
    simp only [mem_erase,mem_univ,and_true] at hr
    obtain ⟨hl,ho⟩ := d.same (s := s) r hr.2.2 hr.2.1 hr.1
    rw [factor,factor,hl,ho]
  rw [Pf.route,Pf.route,← mul_prod_erase _ _ hj,← mul_prod_erase _ (factor W s) hj,
    ← mul_prod_erase _ _ hk,← mul_prod_erase _ (factor W s) hk,he]
  simp only [factor,upperAt,lowerAt,Function.comp_apply,d.L,d.R,if_neg d.ij,if_neg d.ik,
    if_neg d.jk,if_neg d.jk.symm,if_true,swap_apply_left,swap_apply_right]
  rw [sym (s (.inr k)).2 (s (.inl j)).2]
  ring

theorem cancel_cross (sym : ∀ x y, B x y = B y x) : crossSum m a W B i g h s = 0 := by
  rcases g with j|j
  · rcases h with k|k
    · exact closing_swap
    by_cases d : Distinct i j k
    · exact cancel _ _ d.sign d.invol fun v hv ↦ ⟨hv.weave,d.route sym _⟩
    exact cross_impossible fun v hv ↦ d hv.distinct
  exact opening_swap

/-! ## Balance at a column which no edge of the least monomial crosses -/

theorem canceled_routes (s : Table q) (sym : ∀ x y, B x y = B y x) :
    ∑ σ : Perm (Pos q), ε σ * (∑ i, ∑ g, ∑ h, marked m a W B i g h (s ∘ σ)) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro g _
  rw [sum_comm]
  exact sum_eq_zero fun h _ ↦ cancel_cross sym

theorem Sides.balanced (l : Sides U V c) (hs : Layout (U ++ c :: V) s)
    (hd : (block c Z).det ≠ 0)
    (hn : moment (opens 0 (U ++ c :: V)) s (weight (patched c Z)) ≠ 0) :
    excess U = c.s := by
  have he : ((excess U - c.s:ℤ):ℂ) * moment (opens 0 (U ++ c :: V)) s (weight (patched c Z)) = 0 := by
    rw [← canceled_routes (m := opens 0 (U ++ c :: V)) (W := patched c Z)
        (a := U.length) s (kernel_symm c Z),moment,mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [l.all_routes (hs.permute σ) hd,summand]
    split <;> ring
  have hz := (mul_eq_zero.mp he).resolve_right hn
  exact sub_eq_zero.mp (by exact_mod_cast hz)

theorem Least.balance (h : Least (U ++ c :: V) D) (ha : Across D c.low c.high)
    (l : Sides U V c) : excess U = c.s := by
  obtain ⟨q,s,hs,hn⟩ := h.supp
  obtain ⟨Z,hd,hp⟩ := exists_generic hn c
  apply l.balanced hs hd
  rw [h.patch_moment hs ha]
  exact hp

theorem Criterion.balance (A : Criterion) : Balance := by
  intro D U V c hg ha hu hv
  exact (A.least hg).balance ha ⟨hu,hv⟩

theorem Criterion.by_runs (A : Criterion) (r : ColumnRuns) : PolynomialResults :=
  ⟨A.uniform,r,A.balance,A.counts,A.corner,A.empty,A.dual⟩

end Upq.Aq.Pf

end
