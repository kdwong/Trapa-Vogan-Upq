import Upq.Aq.Attach

/-! # Numbering the columns after adjoining a greatest endpoint -/

noncomputable section
open Finset Equiv
namespace Upq.Aq.Pf
open Angular
variable {q n : ℕ} {I J U V : Columns} {c d : Column}
  {D S T : Rows} {t a b : ℤ} {α β γ : Type}
open scoped Classical
variable {s v : Table q} {m : Multiset ℤ}
variable {u : Angular.Row} {ρ : ℤ → ℤ}

theorem retag_shift (a b : ℤ) (I : Columns) (ρ : ℤ → ℤ)
    (h : ∀ x : ℤ, a ≤ x → x < a + I.length → ρ x = b + (x-a)) :
    (cells a I).map (retag ρ) = cells b I ∧ (opens a I).map ρ = opens b I := by
  induction I generalizing a b with
  | nil => simp
  | cons c I ih =>
    rw [List.length_cons] at h
    have he : ρ a = b := by simpa using h a le_rfl (by omega)
    obtain ⟨hc,ho⟩ := ih (a+1) (b+1) (by
      intro x hx hx'
      rw [h x (by omega) (by omega)]
      omega)
    simp only [cells_cons,opens_cons,Multiset.map_add,hc,ho,stripe,Multiset.map_map,
      Function.comp_def,retag,he,Multiset.map_replicate]
    exact ⟨trivial,trivial⟩

theorem extend_entries (c : Column) : (extend c).entries = (c.low-1) ::ₘ c.entries := by
  have hn : ((c.low-1) ::ₘ c.entries).Nodup := by
    rw [Multiset.nodup_cons]
    exact ⟨fun h ↦ by have := Column.mem_entries.mp h; omega,string_nodup _ _⟩
  have he : (extend c).high = c.high := congrArg Band.hi (extend_band c)
  have hn' : (extend c).entries.Nodup := string_nodup _ _
  apply (Multiset.Nodup.ext hn' hn).mpr
  intro x
  rw [Multiset.mem_cons,Column.mem_entries,Column.mem_entries,he]
  have := c.le_high
  change c.low-1 ≤ x ∧ _ ↔ _
  omega

@[simp] theorem stripe_first (t a : ℤ) : stripe a (first t) = {(a,t)} := by
  simp [stripe,Column.entries,first,Column.size,Multiset.range_succ]
@[simp] theorem stripe_foot (t a : ℤ) : stripe a (foot t) = {(a,t)} := by
  simp [stripe,Column.entries,foot,Column.size,Multiset.range_succ]

def inset (a : ℤ) (x : ℤ) : ℤ := if x < a then x+1 else x+2

theorem inset_strict (a : ℤ) : StrictMono (inset a) := by
  intro i j h
  unfold inset; split_ifs <;> omega

theorem add_foot_tags (U V : Columns) (h : AddFoot t I c) :
    ∃ ρ : ℤ → ℤ, StrictMono ρ ∧
      cells 1 (U ++ c :: V) = ((U.length:ℤ) + 1,t) ::ₘ (cells 0 (U ++ I ++ V)).map (retag ρ) ∧
      opens 1 (U ++ c :: V) = (opens 0 (U ++ I ++ V)).map ρ := by
  cases h with
  | point t =>
    refine ⟨inset U.length,inset_strict _,?_⟩
    obtain ⟨hc,ho⟩ := retag_shift 0 1 U (inset U.length)
      (by intro x hx hx'; unfold inset; split <;> omega)
    obtain ⟨hc',ho'⟩ := retag_shift U.length (1+U.length+1) V (inset U.length)
      (by intro x hx hx'; unfold inset; split <;> omega)
    simp only [List.append_nil,cells_append,opens_append,cells_cons,opens_cons,zero_add,
      stripe_foot,Multiset.map_add,hc,ho,hc',ho',show (foot t).r = 0 from rfl,
      Multiset.replicate_zero,Multiset.singleton_add,Multiset.add_cons]
    rw [add_comm (1:ℤ)]
    exact ⟨rfl,trivial⟩
  | more d =>
    refine ⟨fun i ↦ i+1,by intro i j h; dsimp; omega,?_⟩
    obtain ⟨hc,ho⟩ := retag_shift 0 1 (U ++ [d] ++ V) (fun i ↦ i+1) (by intros; omega)
    rw [hc,ho,List.append_assoc,List.singleton_append,cells_append,cells_append,
      opens_append,opens_append,cells_cons,cells_cons,opens_cons,opens_cons]
    simp only [stripe,extend_entries,Multiset.map_cons,Multiset.cons_add,Multiset.add_cons,
      show (extend d).r = d.r from rfl]
    rw [add_comm (1:ℤ)]
    exact ⟨rfl,trivial⟩

def enlarged (u : Angular.Row) (U V : Columns) (c : Column) :=
  first u.u :: (U ++ c :: V)

theorem layout_enlarged (h : AddFoot u.v I c) (hs : Layout (U ++ I ++ V) s) :
    ∃ ρ : ℤ → ℤ, StrictMono ρ ∧ Layout (enlarged u U V c) (attach u (U.length+1) ρ s) ∧
      opens 0 (enlarged u U V c) = 0 ::ₘ (opens 0 (U ++ I ++ V)).map ρ := by
  obtain ⟨ρ,hρ,hc,ho⟩ := add_foot_tags U V h
  refine ⟨ρ,hρ,?_,?_⟩
  · rw [Layout,attach_enum,hs,enlarged,cells_cons,stripe_first,zero_add,hc,
      Multiset.singleton_add]
  rw [enlarged,opens_cons,zero_add,ho,show (first u.u).r = 1 from rfl,
    Multiset.replicate_one,Multiset.singleton_add]

/-! ## A vanishing rectangle forces the new edge, including at ties -/

theorem zero_criterion : rect D a b = 0 ↔
    (∀ x ∈ D, ¬(a ≤ x.u ∧ b ≤ x.v) ∧ ¬(a ≤ x.v ∧ b ≤ x.u)) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | @cons x D ih =>
    rw [rect_cons,Multiset.forall_mem_cons,← ih]
    have := rect_nonneg D a b
    unfold step
    split_ifs <;> omega

theorem extreme_zero (h : Extreme u D) : rect (u ::ₘ D) u.u (u.v+1) = 0 := by
  rw [zero_criterion,Multiset.forall_mem_cons]
  constructor
  · have := u.valid; omega
  intro x hx
  have := h.1 _ hx
  have hb := h.2 _ hx
  have hv := x.valid
  simp only [Angular.Row.γ] at hb
  omega

theorem small_partner {i : Fin q} (h : rect (labels s) u.u (u.v+1) = 0)
    (he : (upperAt s i).2 = u.u) : (lowerAt s i).2 ≤ u.v := by
  have hx := (zero_criterion.mp h _ (edge_mem s i)).1
  simp only [edge,pair,he] at hx
  have := (zero_criterion.mp h _ (edge_mem s i)).2
  simp only [edge,pair,he] at this
  omega

theorem small_column (h : AddFoot t I c) : c.low = t ∧ c.s = lower I + 1 := by
  cases h <;> simp [foot,extend]

theorem from_first (h : Matches (enlarged u U V c) s) :
    ∃ i, upperAt s i = (0,u.u) := by
  have ho : (0:ℤ) ∈ left s := by rw [h.2.1]; simp [enlarged,first]
  obtain ⟨i,hi⟩ := mem_enum.mp ho
  change (upperAt s i).1 = 0 at hi
  refine ⟨i,?_⟩
  have hm : upperAt s i ∈ cells 0 (enlarged u U V c) := h.1.mem _
  rw [enlarged,cells_cons,stripe_first,Multiset.mem_add,Multiset.mem_singleton] at hm
  exact hm.resolve_right fun hx ↦ by have := (mem_cells hx).1; omega

theorem hits_bottom (h : Matches (enlarged u U V c) s)
    (hl : c.low = u.v) (hu : ∀ j ∈ U, u.v < j.low) (hb : excess U + 1 = c.s)
    (hz : rect (labels s) u.u (u.v+1) = 0) :
    ∃ i, upperAt s i = (0,u.u) ∧ lowerAt s i = ((U.length:ℤ)+1,u.v) := by
  obtain ⟨i,hi⟩ := from_first h
  have ht : (upperAt s i).1 = 0 := by rw [hi]
  have hv : (lowerAt s i).2 ≤ u.v := small_partner hz (by rw [hi])
  have hr : (upperAt s i).1 < (lowerAt s i).1 := h.2.2 i
  let L := first u.u :: U
  have hm : Matches (L ++ c :: V) s := h
  have hn : (L.length:ℤ) = U.length+1 := by simp [L]
  have he : excess L = c.s := by
    simp only [L,excess,upper_cons,lower_cons,first,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
    unfold excess at hb
    omega
  have hpass := tally_zero.mp (hm.bypass.trans (sub_eq_zero.mpr he)) i
  unfold Bypass Pass at hpass
  have ha : (lowerAt s i).1 ≤ L.length := by omega
  have he' : (lowerAt s i).1 = L.length := by
    by_contra hne
    have hx : lowerAt s i ∈ cells 0 (first u.u :: (U ++ c :: V)) := h.1.mem _
    rw [cells_cons,stripe_first,Multiset.mem_add,Multiset.mem_singleton,cells_append,
      Multiset.mem_add] at hx
    rcases hx with hx|hx|hx
    · rw [hx] at hr; simp [ht] at hr
    · obtain ⟨d,hd,hd'⟩ := (mem_cells hx).2.2
      exact (not_lt.mpr hv) (lt_of_lt_of_le (hu _ hd) (Column.mem_entries.mp hd').1)
    have := (mem_cells hx).1
    omega
  have hk : c.low ≤ (lowerAt s i).2 := (Column.mem_entries.mp (hm.1.middle (.inr i) he')).1
  exact ⟨i,hi,Prod.ext (he'.trans hn) (le_antisymm hv (hl ▸ hk))⟩

theorem forced_edge (h : Matches (enlarged u U V c) s)
    (hl : c.low = u.v) (hu : ∀ j ∈ U, u.v < j.low) (hb : excess U + 1 = c.s)
    (hz : rect (labels s) u.u (u.v+1) = 0) : u ∈ labels s := by
  obtain ⟨i,hi,hj⟩ := hits_bottom h hl hu hb hz
  exact mem_enum.mpr ⟨i,pair_eq.mpr (.inl ⟨by rw [hi],by rw [hj]⟩)⟩

/-! ## Insertion of a greatest endpoint, Lemma 27.7 -/

theorem enlarged_adm (hf : AddFoot u.v I c) (hg : Gives D (U ++ I ++ V))
    (he : Extreme u D) (hu : ∀ i ∈ U, u.v < i.low) (hv : ∀ i ∈ V, i.high ≤ c.high) :
    Admissible (enlarged u U V c) := by
  have h₁ (i) (hi : i ∈ U) : i.high ≤ u.u := hg.bounds he _ (by simp [hi])
  have h₂ : c.high ≤ u.u := by
    have hh : c.high = u.v ∨ ∃ d ∈ I, c.high = d.high := by
      generalize u.v = t at hf ⊢
      cases hf with
      | point t => exact Or.inl (congrArg Band.hi (foot_band t))
      | more d => exact Or.inr ⟨d,by simp,congrArg Band.hi (extend_band d)⟩
    rcases hh with h|⟨d,hd,h⟩
    · exact h.trans_le u.valid
    exact h.trans_le (hg.bounds he _ (by simp [hd]))
  have hh := admissible_iff.mp hg.adm
  rw [List.pairwise_append,List.pairwise_append] at hh
  rw [admissible_iff,enlarged,List.pairwise_cons,List.pairwise_append,List.pairwise_cons]
  constructor
  · intro i hi
    right
    have hx : (first u.u).high = u.u := by simp [first,Column.high,Column.size]
    rw [hx]
    rcases List.mem_append.mp hi with hi|hi
    · exact h₁ _ hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact h₂
    exact (hv _ hi).trans h₂
  refine ⟨hh.1.1,⟨fun i hi ↦ Or.inr (hv i hi),hh.2.1⟩,?_⟩
  intro i hi j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact Or.inl ((small_column hf).1.trans_le (hu _ hi).le)
  exact hh.2.2 i (List.mem_append_left _ hi) j hj

theorem support_enlarged (hf : AddFoot u.v I c) (hs : Signature (U ++ I ++ V) q q)
    (hu : ∀ j ∈ U, u.v < j.low) (hb : excess U + 1 = c.s)
    (hz : rect (u ::ₘ S) u.u (u.v+1) = 0) :
    Support (enlarged u U V c) (u ::ₘ S) ↔ Support (U ++ I ++ V) S := by
  obtain ⟨s,hs⟩ := layout hs
  obtain ⟨ρ,hρ,hv,ho⟩ := layout_enlarged hf hs
  rw [hv.support,hs.support,ho,marked_coeff s _ _ hρ (by omega)]
  · have hh : (q:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
    exact mul_ne_zero_iff.trans (and_iff_right hh)
  intro σ h hD
  rw [← ho] at h
  have hm : Matches (enlarged u U V c) _ := ⟨hv.permute σ,h⟩
  obtain ⟨i,hi,hj⟩ := hits_bottom hm (small_column hf).1 hu hb (by rw [hD]; exact hz)
  exact ⟨i,hv.injective hi,hv.injective hj⟩

theorem Criterion.corner (A : Criterion) : Corner := by
  intro D u U V I c he hf hg hu hv hb
  have ha := enlarged_adm hf hg he hu hv
  have hb' : excess U + 1 = c.s := by rw [hb,(small_column hf).2]; simp
  have hz := extreme_zero he
  have hl := A.least hg
  have hs := (support_enlarged hf hg.sig hu hb' hz).mpr hl.supp
  obtain ⟨T,hT⟩ := A.exists_of_support ha hs
  have hz' := le_antisymm ((hT.le _ hs u.u (u.v+1)).trans_eq hz) (rect_nonneg _ _ _)
  obtain ⟨s,hm,hs'⟩ := hT.supp.matches
  have hu' : u ∈ T := by
    rw [← hs']
    exact forced_edge hm (small_column hf).1 hu hb' (by rw [hs']; exact hz')
  obtain ⟨S,rfl⟩ := Multiset.exists_cons_of_mem hu'
  have hS := (support_enlarged hf hg.sig hu hb' hz').mp hT.supp
  have hle : Precedes S D := by
    intro a b
    have hh := hT.le _ hs a b
    rw [rect_cons,rect_cons] at hh
    exact le_of_add_le_add_left hh
  have hd := hle.antisymm (hl.le _ hS)
  subst S
  exact hT.gives A ha

end Upq.Aq.Pf

end
