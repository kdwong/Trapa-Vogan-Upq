import Upq.Aq.LeadingSign
import Upq.Aq.Shorten

/-! # Lemma 27.4. No pair straddles the entire interval -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}

namespace Opposition

/-- A pair with lower endpoint below t can be reached through its
upper endpoint, provided the latter is at least t. -/
theorem straddling (hp : positive D) (ht : polynomial D t)
    (hv : v ∈ D) (hl : v.v < t) (hh : t ≤ v.u) : Reach D t v.u := by
  induction D using Multiset.strongInductionOn generalizing t with
  | _ D ih =>
    obtain ⟨u,R,rfl,hu⟩ := leading_row (card_pos.mp (card_pos_iff_exists_mem.mpr ⟨v,hv⟩))
    by_cases he : u.v < t
    · apply reaches_top hp ht (atMost_cons.mpr ⟨le_rfl,hu.1⟩) hv hh
      exact fun _ ↦ ⟨u,mem_cons_self _ _,rfl,by unfold Row.γ; omega⟩
    have hm : v ∈ R := (mem_cons.mp hv).resolve_left (by rintro rfl; omega)
    have hR : positive R := delete_positive hu hp
    rcases (le_of_not_gt he).eq_or_lt with e|e
    · subst t
      by_cases eq : u.v = v.u
      · have hs : slot u.γ u.v = u := ((slot_eq rfl).mpr (.inr rfl)).symm
        refine ⟨u ::ₘ 0,cons_le_cons _ (by simp),?_⟩
        rw [← eq]
        simpa only [hs] using Run.step (b := u.γ) (t := u.v) (D := 0) (x := u.v)
          (by simp [AtMost]) (by simpa using Run.nil (u.v+1))
      obtain ⟨U,hU,hr⟩ := ih R (lt_cons_self _ _) hR (delete_at hu hp ht) hm (by omega) (by omega)
      have hs : slot u.γ u.v = u := ((slot_eq rfl).mpr (.inr rfl)).symm
      exact ⟨_,cons_le_cons _ hU,by simpa only [hs] using Run.step (hu.1.mono hU) hr⟩
    · exact (ih R (lt_cons_self _ _) hR (delete_above hu hp ht e) hm hl hh).mono
        (le_cons_self _ _)

theorem across (hp : positive D) (ht : polynomial D t) (he : Extent D t x) :
    Across D t x := by
  intro v hv hl
  by_cases h : t ≤ v.u
  · exact he.maximal (straddling hp ht hv hl h)
  have := he.1.bound
  omega

theorem reverse_across (hp : positive D) (ht : polynomial (dual D) (-z))
    (he : ReverseExtent D y z) : Across D y z := by
  simpa using (across ((dual_positive D).mpr hp) ht he).dual

theorem absent (he : Extent D t (t-1)) (hv : v ∈ D) : v.u ≠ t ∧ v.v ≠ t := by
  rw [← not_or,← slot_eq (x := v) rfl]
  intro eq
  apply he.2
  rw [sub_add_cancel]
  obtain ⟨R,rfl⟩ := exists_cons_of_mem hv
  refine ⟨v ::ₘ 0,cons_le_cons _ (by simp),?_⟩
  exact (show slot v.γ t = v from eq.symm) ▸
    (Run.step (b := v.γ) (t := t) (D := 0) (x := t) (by simp [AtMost]) (by simpa using Run.nil (t+1)))

end Opposition
end Upq.Angular
