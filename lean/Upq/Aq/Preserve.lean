import Upq.Aq.Extent

/-! # Lemma 28.3. Preservation of the reverse interval under one shift -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}


theorem Across.mono (h : Across D t x) (le : S ≤ D) : Across S t x :=
  fun _ hv ↦ h _ (mem_of_le le hv)

theorem Across.dual (h : Across D t x) : Across (Angular.dual D) (-x) (-t) := by
  intro v hv he
  have hm : v.dual ∈ D := by simpa using dual_mem.mpr hv
  have hu : -v.u < t → -v.v ≤ x := h _ hm
  omega

theorem Run.small (hr : Run S y z) (ha : Across S t x) (hy : y < t) :
    AtMost (x+y) S := by
  cases hr with
  | nil => simp [AtMost]
  | @step T c y z hc ht =>
    have h := ha _ (mem_cons_self _ _) ((slot_bounds c y).1.trans_lt hy)
    change max y (c-y) ≤ x at h
    have hm : AtMost c (slot c y ::ₘ T) := atMost_cons.mpr ⟨by simp,hc⟩
    exact fun _ hv ↦ le_trans (hm _ hv) (by omega)

theorem ShiftRun.large (h : ShiftRun D W t x) (ha : Across D y z) (hx : z < x) :
    AtLeast (x+y) D := by
  cases h with
  | nil => simp [AtLeast]
  | @last U V t x b hb hh =>
    have h := ha _ (mem_cons_self _ _)
    have hu := (slot_bounds b x).2
    have he : y ≤ min x (b-x) := le_of_not_gt (fun hl ↦ hx.not_ge (hu.trans (h hl)))
    refine atLeast_cons.mpr ⟨by rw [slot_γ]; omega,fun v hv ↦ ?_⟩
    exact le_trans (by omega) (hb v hv)

theorem ShiftRun.endpoints (h : ShiftRun D W t x) (ha : AtLeast b D) (hy : y ≤ t)
    (hx : x+y ≤ b) : ∀ v ∈ W, y ≤ v.v := by
  induction h with
  | nil => simp
  | @last U V t x c hb hh ih =>
    have hp := atLeast_cons.mp ha
    rw [slot_γ] at hp
    have := hh.runs.1.bound
    intro v hv
    rcases mem_cons.mp hv with rfl|hv
    · simp [slot,pair]; omega
    exact ih hp.2 hy (by omega) _ hv

theorem Step.preserve (h : Step D t x S) (hg : ReverseExtent D y z)
    (ht : y < t) (hz : z < x) (ha : Across D t x) (hb : Across D y z) :
    ReverseExtent S y z := by
  obtain ⟨U,V,R,rfl,rfl,hu⟩ := h.movement
  have hl := hu.large (hb.mono le_self_add) hz
  have hm := hu.endpoints hl ht.le le_rfl
  apply reverse_of_reach
  · obtain ⟨E,he,hE⟩ := hg.reach
    obtain ⟨P,hp,hP,_⟩ := hu.meet hE he rfl hl (hE.small (ha.mono he) ht)
    exact ⟨_,hp,hP⟩
  · rintro ⟨E,he,hE⟩
    have hs : Across (V+R) y z := by
      intro w hw hw'
      rcases mem_add.mp hw with hv|hr
      · exact (hw'.not_ge (hm _ hv)).elim
      exact hb _ (mem_add.mpr (.inr hr)) hw'
    have hc := hE.small (hs.mono he) (by omega)
    have hr := separated_lower he (hu.angular hl) hc (by omega)
    have := hg.earliest ⟨_,hr.trans le_add_self,hE⟩
    omega

end Upq.Angular
