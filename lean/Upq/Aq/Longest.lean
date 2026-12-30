import Upq.Aq.Runs

/-! # Maximality in Section 27 -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}


theorem tail_le (hc : AtMost c R)
    (hb : AtMost b D)
    (hle : slot c t ::ₘ R ≤ slot b t ::ₘ D) : R ≤ D := by
  by_cases he : c = b
  · subst c
    exact (cons_le_cons_iff _).mp hle
  have hg : c ≤ b := by
    have hm := mem_of_le hle (mem_cons_self _ _)
    simpa using atMost_cons.mpr ⟨(slot_γ b t).le,hb⟩ _ hm
  apply le_delete_row ((le_cons_self R _).trans hle)
  intro e
  have hd := hc _ e
  rw [slot_γ] at hd
  omega

namespace Chain

theorem maximal (h : Chain D t S r) (hx : Reach D t x) : x < stopLabel D t r := by
  induction h generalizing x with
  | nil =>
    obtain ⟨R,hr,hR⟩ := hx
    have hc := card_le_card hr
    have := hR.bound
    simp only [stopLabel,card_zero] at *
    omega
  | @take D S t b r hb hh ih =>
    rw [stop_take]
    obtain ⟨R,hr,hR⟩ := hx
    cases hR with
    | nil =>
      have := hh.bounds.1
      unfold stopLabel
      omega
    | step hc ht => exact ih ⟨_,tail_le hc hb hr,ht⟩
  | pass hb hn _ ih =>
    rw [stop_pass]
    obtain ⟨R,hr,hR⟩ := hx
    exact ih ⟨_,hR.removed hr hb hn,hR⟩

theorem selected (h : Chain D t S r) :
    ∃ U V R, D = U + R ∧ S = V + R ∧ R.card = r ∧
      Run U t (stopLabel D t r - 1) ∧ Run V (t+1) (stopLabel D t r) := by
  induction h with
  | nil t =>
    exact ⟨0,0,0,by simp,by simp,rfl,by simpa [stopLabel] using Run.nil t,
      by simpa [stopLabel] using Run.nil (t+1)⟩
  | @take D S t b r hb hh ih =>
    obtain ⟨U,V,R,rfl,rfl,hr,h₁,h₂⟩ := ih
    rw [stop_take]
    exact ⟨_,_,R,(cons_add _ _ _).symm,(cons_add _ _ _).symm,hr,
      Run.step (atMost_add.mp hb).1 h₁,Run.step (atMost_add.mp (hh.angular hb)).1 h₂⟩
  | @pass D S u t r hb hn hh ih =>
    obtain ⟨U,V,R,rfl,rfl,hr,h₁,h₂⟩ := ih
    rw [stop_pass]
    exact ⟨U,V,u ::ₘ R,by rw [add_cons],by rw [add_cons],by simp [hr],h₁,h₂⟩

theorem reaches (h : Chain D t S r) : Reach D t (stopLabel D t r - 1) := by
  obtain ⟨U,V,R,hD,hS,_,hu,_⟩ := h.selected
  exact ⟨U,Multiset.le_iff_exists_add.mpr ⟨R,hD⟩,hu⟩

theorem again (h : Chain D t S r) : Reach S (t+1) (stopLabel D t r) := by
  obtain ⟨U,V,R,hD,hS,_,_,hv⟩ := h.selected
  exact ⟨V,Multiset.le_iff_exists_add.mpr ⟨R,hS⟩,hv⟩

theorem unused_eq (h : Chain D t S r) (k : Chain D t W s) : r = s := by
  have h₁ := h.maximal k.reaches
  have h₂ := k.maximal h.reaches
  unfold stopLabel at *
  omega

end Chain
end Upq.Angular
