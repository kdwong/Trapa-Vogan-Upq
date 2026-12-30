import Upq.Aq.Bands

/-! # Adjoining a sufficiently low endpoint -/

namespace Upq.Aq
open Angular Angular.Opposition Multiset
variable {D S R : Rows} {c d e : Band} {I : List Band}
  {t x z : ℤ} {u v : Angular.Row}


/-- Both minima occur strictly on the new row. -/
structure Low (u : Angular.Row) (D : Rows) : Prop where
  bottom : ∀ v ∈ D, u.v < v.v
  angle : ∀ v ∈ D, u.γ < v.γ

theorem low_exists (D : Rows) (x t : ℤ) : ∃ u : Angular.Row, u.u = x ∧ u.v < t ∧ Low u D := by
  induction D using Multiset.induction_on generalizing t with
  | empty => exact ⟨⟨x,min x (t-1),min_le_left _ _⟩,rfl,by dsimp; omega,
      ⟨by simp,by simp⟩⟩
  | cons v D ih =>
    obtain ⟨u,hu,hv,hl⟩ := ih (min t (min v.v (v.γ-x)))
    refine ⟨u,hu,by omega,⟨?_,?_⟩⟩
    · intro w hw
      rcases mem_cons.mp hw with rfl|hw
      · omega
      exact hl.bottom _ hw
    · intro w hw
      rcases mem_cons.mp hw with rfl|hw
      · unfold Angular.Row.γ at *; omega
      exact hl.angle _ hw

theorem Low.extreme (h : Low u D) : Extreme u.dual (dual D) := by
  have he (v : Angular.Row) (hv : v ∈ dual D) : v.u < u.dual.u := by
    have hm : v.dual ∈ D := by simpa using dual_mem.mpr hv
    have hh : u.v < -v.u := h.bottom _ hm
    change _ < -u.v
    omega
  exact ⟨fun _ hv ↦ (he _ hv).le,fun _ hv hv' ↦ ((he _ hv).ne hv').elim⟩

theorem Low.shift (h : Low u D) (hm : Step D t x S) : Low u S := by
  obtain ⟨r,hr,-⟩ := hm
  induction hr with
  | nil => exact h
  | @take D S t b r hb hh ih =>
    have hl := ih ⟨fun _ hv ↦ h.bottom _ (mem_cons_of_mem hv),
      fun _ hv ↦ h.angle _ (mem_cons_of_mem hv)⟩
    constructor
    · intro v hv
      rcases mem_cons.mp hv with rfl|hv
      · have he := h.bottom _ (mem_cons_self _ _)
        simp only [slot,pair] at *
        omega
      exact hl.bottom _ hv
    · intro v hv
      rcases mem_cons.mp hv with rfl|hv
      · have he := h.angle _ (mem_cons_self _ _)
        rw [slot_γ] at he ⊢
        omega
      exact hl.angle _ hv
  | pass _ _ _ ih =>
    have hl := ih ⟨fun _ hv ↦ h.bottom _ (mem_cons_of_mem hv),
      fun _ hv ↦ h.angle _ (mem_cons_of_mem hv)⟩
    exact ⟨fun w hw ↦ (mem_cons.mp hw).elim (fun he ↦ h.bottom _ (mem_cons.mpr (.inl he)))
      (hl.bottom _),fun w hw ↦ (mem_cons.mp hw).elim
        (fun he ↦ h.angle _ (mem_cons.mpr (.inl he))) (hl.angle _)⟩

theorem Low.forward (h : Low u D) (hm : Step D t x S) (he : u.u ≤ x) :
    Step (u ::ₘ D) t x (u ::ₘ S) := by
  obtain ⟨r,hr,hx⟩ := hm
  refine ⟨r+1,hr.last_pass (fun _ hv ↦ (h.angle _ hv).le) ?_,by rw [stop_pass,hx]⟩
  intro e
  have := (slot_bounds u.γ (stopLabel D t r)).2
  rw [e] at this
  omega

theorem Low.reverse (h : Low u D) (he : ReverseExtent D t x) (hx : u.u < x) :
    ReverseExtent (u ::ₘ D) t x := by
  obtain ⟨S,r,hr,hs⟩ := Extent.move he
  rw [ReverseExtent,dual_cons]
  apply Step.exact (S := u.dual ::ₘ S)
  refine ⟨r+1,Chain.pass ?_ ?_ hr,by rw [stop_pass,hs]⟩
  · intro v hv
    have hv' : v.dual ∈ D := by simpa using dual_mem.mpr hv
    have := h.angle _ hv'
    rw [Angular.Row.dual_γ] at this ⊢
    omega
  · intro hm
    rcases mem_cons.mp hm with he'|he'
    · have hh := (slot_bounds u.dual.γ (-x)).1
      rw [he'] at hh
      change -u.u ≤ -x at hh
      omega
    have hm' := dual_mem.mpr he'
    rw [dual_dual] at hm'
    have ht := h.angle _ hm'
    rw [Angular.Row.dual_γ,slot_γ,Angular.Row.dual_γ] at ht
    omega

end Upq.Aq
