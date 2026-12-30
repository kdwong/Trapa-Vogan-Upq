import Upq.TailCrossings
import Upq.HeadMap

/-! # Restriction of the opposition form to the extremal face -/

noncomputable section
namespace Upq.Angular.Order
variable {n : ℕ} {L : Space n} {M : Space (n+1)}
  (A : Order n) (x : Row) (k : Fin (n+1)) (F : L.HeadMap M x.γ)
  (h : L.Rational) (h' : M.Rational)

include h h'

omit h in
theorem hit_head (hb : ∀ i, A.γ i ≤ x.γ) (c : Crossing (n+1)) (hne : c.i ≠ c.j)
    (hc : c.tailOnly = false) (v : L.V) (hv : v ∈ L.weight A.γ) :
    M.exchange (frontWeight A.γ x.γ) c.i c.j c.x (F.f v) = F.f v := by
  obtain ⟨i,j,t⟩ := c
  simp only [Crossing.tailOnly,decide_eq_false_iff_not] at hc
  change i ≠ j at hne
  change M.exchange _ i j t _ = _
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact False.elim (hne rfl)
  · exact F.head_first hb _ _ _
  · exact F.head_second h' hb _ _ hv
  · exact False.elim (hc ⟨Fin.succ_ne_zero _,Fin.succ_ne_zero _⟩)

theorem head_product (hb : ∀ i, A.γ i ≤ x.γ) (w : List (Crossing (n+1)))
    (hw : ∀ c ∈ w, c.i ≠ c.j) (t : List (Crossing n))
    (ht : w.filter Crossing.tailOnly = t.map Crossing.liftTail)
    (v : L.V) (hv : v ∈ L.weight A.γ) :
    (A.prepend x k).operator M w (F.f v) = F.f (A.operator L t v) := by
  induction w generalizing t v with
  | nil =>
    have : t = [] := List.map_eq_nil_iff.mp ht.symm
    subst t
    rfl
  | cons c w ih =>
    have hw' : ∀ d ∈ w, d.i ≠ d.j := fun d hd ↦ hw _ (List.mem_cons_of_mem _ hd)
    rw [operator,Module.End.mul_apply,prepend_γ]
    cases hc : c.tailOnly with
    | false =>
      rw [A.hit_head x F h' hb c (hw c List.mem_cons_self) hc v hv]
      exact ih hw' t (by simpa [List.filter_cons,hc] using ht) v hv
    | true =>
      cases t with
      | nil => simp [hc] at ht
      | cons d t =>
        simp only [List.filter_cons,hc,if_true,List.map_cons,List.cons.injEq] at ht
        rw [ht.1,operator,Module.End.mul_apply]
        simp only [Crossing.liftTail,F.old_exchange h h']
        exact ih hw' t ht.2 _ (h.exchange_stable _ _ _ hv)

theorem head_H {D : Rows} (ha : (A.prepend x k).Presents D) (hb : ∀ i, A.γ i ≤ x.γ)
    (v : L.V) (hv : v ∈ L.weight A.γ) :
    (A.prepend x k).H M (F.f v) = F.f (A.H L v) :=
  A.head_product x k F h h' hb _ (fun c hc ↦ ((A.prepend x k).regular ha c hc).1)
    _ (A.tail_word x k) v hv

end Upq.Angular.Order
