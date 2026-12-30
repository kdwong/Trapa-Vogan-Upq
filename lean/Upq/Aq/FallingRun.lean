import Upq.Aq.Shorten
import Upq.Requests

/-! # Successive endpoints under the inequalities at angular cuts -/

namespace Upq.Angular
open Multiset
variable {D : Rows} {u : Row} {t : ℤ}

theorem Falling.previous (h : Falling D t) (hb : AtMost (2*t) D)
    (hu : u ∈ D) (ht : t < u.u) :
    ∃ v ∈ D, u.γ ≤ v.γ ∧ v.u = u.u - 1 := by
  let L := D.filter fun v ↦ u.γ ≤ v.γ
  let R := D.filter fun v ↦ ¬ u.γ ≤ v.γ
  have hc : Cut L R := fun _ hm _ hn ↦ lt_of_lt_of_le
    (not_le.mp (mem_filter.mp hn).2) (mem_filter.mp hm).2
  have hf := h L R (filter_add_not _ _).symm hc _ ht
  have hp : 0 < occurrences L (u.u - 1) := by
    refine lt_of_lt_of_le ?_ hf
    have hu' : u ∈ L := mem_filter.mpr ⟨hu,le_rfl⟩
    have := count_pos.mpr (mem_map.mpr ⟨u,hu',rfl⟩ : u.u ∈ L.map Row.u)
    unfold occurrences
    omega
  unfold occurrences at hp
  rcases Nat.add_pos_iff_pos_or_pos.mp hp with hh|hh
  · obtain ⟨v,hv,he⟩ := mem_map.mp (count_pos.mp hh)
    exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,he⟩
  obtain ⟨v,hv,he⟩ := mem_map.mp (count_pos.mp hh)
  refine ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,?_⟩
  have hv' := hb v (mem_filter.mp hv).1
  have := v.valid
  unfold Row.γ at hv'
  omega

theorem Falling.run {u : Row} (h : Falling D t) (hb : AtMost (2*t) D)
    (hu : u ∈ D) (ht : t ≤ u.u) :
    ∃ R ≤ D, Run R t u.u ∧ AtLeast u.γ R ∧ ∀ x ∈ R, x.u ≤ u.u := by
  by_cases he : t = u.u
  · refine ⟨{u},singleton_le.mpr hu,?_,by simp [AtLeast],by simp⟩
    have hu' : slot u.γ t = u := ((slot_eq rfl).mpr (.inl he.symm)).symm
    change Run (u ::ₘ 0) t u.u
    simpa only [hu',add_sub_cancel_right,he.symm] using
      (Run.step (b := u.γ) (t := t) (by simp [AtMost]) (Run.nil (t+1)))
  obtain ⟨v,hv,hle,hp⟩ := h.previous hb hu (lt_of_le_of_ne ht he)
  obtain ⟨R,hr,hrun,ha,hm⟩ := h.run hb hv (by omega)
  have hu' : u ∉ R := fun hh ↦ by have := hm _ hh; omega
  have hle' : AtLeast u.γ R := fun _ hx ↦ hle.trans (ha _ hx)
  refine ⟨u ::ₘ R,?_,?_,atLeast_cons.mpr ⟨le_rfl,hle'⟩,?_⟩
  · obtain ⟨W,hw⟩ := exists_cons_of_mem hu
    rw [hw] at hr ⊢
    exact cons_le_cons _ (le_delete_row hr hu')
  · have he' : slot u.γ u.u = u := ((slot_eq rfl).mpr (.inl rfl)).symm
    simpa only [hp,sub_add_cancel,he'] using hrun.append hle'
  intro x hx
  rcases mem_cons.mp hx with rfl|hx
  · exact le_rfl
  have := hm _ hx
  omega
termination_by (u.u - t).toNat
decreasing_by omega

theorem Falling.reach (h : Falling D t) (hb : AtMost (2*t) D)
    (hu : u ∈ D) (ht : t ≤ u.u) : Reach D t u.u := by
  obtain ⟨R,hr,hrun,_⟩ := h.run hb hu ht
  exact ⟨R,hr,hrun⟩

end Upq.Angular
