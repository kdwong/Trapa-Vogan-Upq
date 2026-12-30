import Upq.OldCrossings
import Upq.CompactFace

/-! # Restriction of the opposition form to the extremal face -/

noncomputable section
namespace Upq.Angular.Order
variable {n : ℕ} {L : Space n} {M : Space (n+1)}
  (A : Order n) (x : Row) (k : Fin (n+1)) (F : L.Face M x.γ)
  (h : L.Rational) (h' : M.Rational)

include h h'

omit h in
theorem hit_new (hb : ∀ i, x.γ ≤ A.γ i) (c : Crossing (n+1)) (hne : c.i ≠ c.j)
    (hc : c.old = false) (v : L.V) (hv : v ∈ L.weight A.γ) :
    M.exchange (extendWeight A.γ x.γ) c.i c.j c.x (F.f v) = F.f v := by
  obtain ⟨i,j,t⟩ := c
  simp only [Crossing.old,decide_eq_false_iff_not] at hc
  change i ≠ j at hne
  change M.exchange _ i j t _ = _
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact False.elim (hne rfl)
  · exact F.new_first h' hb _ _ hv
  · exact F.new_second hb _ _ _
  · exact False.elim (hc ⟨Fin.castSucc_ne_last _,Fin.castSucc_ne_last _⟩)

theorem face_product (hb : ∀ i, x.γ ≤ A.γ i) (w : List (Crossing (n+1)))
    (hw : ∀ c ∈ w, c.i ≠ c.j) (t : List (Crossing n))
    (ht : w.filter Crossing.old = t.map Crossing.includeOld)
    (v : L.V) (hv : v ∈ L.weight A.γ) :
    (A.append x k).operator M w (F.f v) = F.f (A.operator L t v) := by
  induction w generalizing t v with
  | nil =>
    have : t = [] := List.map_eq_nil_iff.mp ht.symm
    subst t
    rfl
  | cons c w ih =>
    have hw' : ∀ d ∈ w, d.i ≠ d.j := fun d hd ↦ hw _ (List.mem_cons_of_mem _ hd)
    rw [operator,Module.End.mul_apply,append_γ]
    cases hc : c.old with
    | false =>
      rw [A.hit_new x F h' hb c (hw c List.mem_cons_self) hc v hv]
      exact ih hw' t (by simpa [List.filter_cons,hc] using ht) v hv
    | true =>
      cases t with
      | nil => simp [hc] at ht
      | cons d t =>
        simp only [List.filter_cons,hc,if_true,List.map_cons,List.cons.injEq] at ht
        rw [ht.1,operator,Module.End.mul_apply]
        simp only [Crossing.includeOld,F.old_exchange h h']
        exact ih hw' t ht.2 _ (h.exchange_stable _ _ _ hv)

theorem face_H {D : Rows} (ha : (A.append x k).Presents D) (hb : ∀ i, x.γ ≤ A.γ i)
    (v : L.V) (hv : v ∈ L.weight A.γ) :
    (A.append x k).H M (F.f v) = F.f (A.H L v) :=
  A.face_product x k F h h' hb _ (fun c hc ↦ ((A.append x k).regular ha c hc).1)
    _ (A.old_word x k) v hv

end Upq.Angular.Order
