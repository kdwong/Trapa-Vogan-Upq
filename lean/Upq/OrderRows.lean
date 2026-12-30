import Upq.Adjoining

/-! # Extremal and leading rows in the angular and radial orders -/

namespace Upq.Angular
open Multiset

variable {L D R : Rows} {x y : Row}

theorem two_max (D : Rows) (hd : D ≠ 0) (f g : Row → ℤ) :
    ∃ x R, D = x ::ₘ R ∧ (∀ y ∈ R, f y ≤ f x) ∧
      ∀ y ∈ R, f y = f x → g y ≤ g x := by
  obtain ⟨z,hz,hf⟩ := exists_max_image f hd
  have hne : D.filter (fun x ↦ f x = f z) ≠ 0 :=
    card_pos.mp (card_pos_iff_exists_mem.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩)
  obtain ⟨x,hx,hg⟩ := exists_max_image g hne
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨R,rfl⟩ := exists_cons_of_mem hx
  refine ⟨x,R,rfl,fun y hy ↦ (hf y (mem_cons_of_mem hy)).trans_eq he.symm,?_⟩
  exact fun y hy e ↦ hg _ (mem_filter.mpr ⟨mem_cons_of_mem hy,e.trans he⟩)

theorem extreme_row (hd : D ≠ 0) : ∃ x R, D = x ::ₘ R ∧ Extreme x R :=
  two_max D hd Row.u Row.γ

theorem leading_row (hd : D ≠ 0) : ∃ x R, D = x ::ₘ R ∧ Leading x R :=
  two_max D hd Row.γ Row.u

theorem Extreme.mono (h : Extreme x D) (hl : L ≤ D) : Extreme x L :=
  ⟨fun _ hx ↦ h.1 _ (mem_of_le hl hx),fun _ hx ↦ h.2 _ (mem_of_le hl hx)⟩

theorem Leading.mono (h : Leading x D) (hl : L ≤ D) : Leading x L :=
  ⟨h.1.mono hl,fun _ hx ↦ h.2 _ (mem_of_le hl hx)⟩

theorem Extreme.cons (h : Extreme x D) (hu : y.u ≤ x.u) (hb : y.γ ≤ x.γ) :
    Extreme x (y ::ₘ D) := by
  constructor
  · intro z hz
    rcases mem_cons.mp hz with rfl|hz
    · exact hu
    · exact h.1 _ hz
  · intro z hz
    rcases mem_cons.mp hz with rfl|hz
    · exact fun _ ↦ hb
    · exact h.2 _ hz

theorem upper_part (x : Row) (D : Rows) :
    ∃ L R, D = L+R ∧ (∀ y ∈ L, x.γ < y.γ) ∧ AtMost x.γ R := by
  refine ⟨D.filter (fun y ↦ x.γ < y.γ),D.filter (fun y ↦ ¬ x.γ < y.γ),
    (filter_add_not _ _).symm,fun _ h ↦ (mem_filter.mp h).2,?_⟩
  exact fun _ h ↦ le_of_not_gt (mem_filter.mp h).2

theorem leading_before (hl : ∀ y ∈ L, x.γ < y.γ) (hr : AtMost x.γ R) : Cut L (x ::ₘ R) :=
  fun y hy _ hz ↦ ((atMost_cons.mpr ⟨le_refl _,hr⟩) _ hz).trans_lt (hl y hy)

theorem Extreme.lower_bound (he : Extreme x D) (hy : y ∈ D) (hb : x.γ < y.γ) :
    x.v + 1 < y.v := by
  have hu := he.1 y hy
  have hn : y.u ≠ x.u := fun h ↦ hb.not_ge (he.2 y hy h)
  unfold Row.γ at hb
  omega

theorem Leading.compare (h : Leading x (y ::ₘ D)) (hy : x.u < y.u) : y.v + 1 < x.v := by
  have hm : y ∈ y ::ₘ D := mem_cons_self _ _
  have hb := h.1 y hm
  have hn : y.γ ≠ x.γ := fun he ↦ hy.not_ge (h.2 y hm he)
  unfold Row.γ at hb hn
  omega

end Upq.Angular
