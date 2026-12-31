import Upq.CompactLifting

/-! # Isotypic projections for locally finite rational modules -/

noncomputable section
open Finset Submodule
namespace Upq.Compact.Split
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Action p q V} {S W : Submodule ℂ V} {x : V}

variable {μ ν : Dominant p q} {P : Dominant p q → Prop}

lemma upper_exists (hr : Rational E) {S : Submodule ℂ V} (hs : UpperStable E S) (hne : S ≠ ⊥) :
    ∃ ν, ∃ v ∈ S, v ∈ highest E ν ∧ v ≠ 0 := by
  have hb : Stable E ⊥ := by
    intro i j _ x hx
    rw [(show x = 0 from hx),map_zero]; exact zero_mem _
  obtain ⟨ν,v,hv,hn,hd,hk⟩ := highest_mod hr hs hb (fun h ↦ hne (bot_unique h))
  refine ⟨ν,v,hv,?_,fun e ↦ hn (show v ∈ (⊥ : Submodule ℂ V) from e)⟩
  intro i j e
  split
  · subst j; exact hd _
  · rw [zero_smul]; exact hk _ _ e ‹_›

lemma top_exists (hr : Rational E) (hs : Stable E S) (hne : S ≠ ⊥) :
    ∃ ν, ∃ v ∈ S, v ∈ highest E ν ∧ v ≠ 0 :=
  upper_exists hr (fun i j e ↦ hs i j (same_row e)) hne

lemma top_in_part (hr : Rational E) (h : x ∈ part E S P)
    (ht : x ∈ highest E ν) (hn : x ≠ 0) : P ν := by
  by_contra hp
  have hb : x ∈ span ℂ (bigger E ν) := by
    refine larger hr h (top_wt ht) (fun μ hμ ↦ ⟨le_rfl,fun he ↦ ?_⟩)
    exact False.elim (hp ((Subtype.ext (entry_injective he) : ν = μ).symm ▸ hμ))
  have hw := weight_part (fun _ : Unit ↦ cas E) (A := bigger E ν)
    (a := fun _ ↦ (value (entry ν.val) : ℂ))
    (by rintro y ⟨b,_,hy⟩; exact ⟨fun _ ↦ b,fun _ ↦ hy⟩) hb
    (fun _ ↦ cas_top hr (top_wt ht) (top_kill ht))
  apply hn
  refine (show span ℂ _ ≤ (⊥ : Submodule ℂ V) from ?_) hw
  refine span_le.mpr ?_
  rintro y ⟨⟨b,hb,he⟩,hy⟩
  by_contra hny
  exact hb.ne (Complex.ofReal_injective (smul_left_injective ℂ
    (fun h ↦ hny (show y ∈ (⊥ : Submodule ℂ V) from h)) ((hy ()).symm.trans he)))

lemma iso_le (hr : Rational E) (hp : P μ) : isotype E μ ≤ part E ⊤ P :=
  sInf_le ⟨part_stable hr,fun _ hx ↦ (Word.top (mem_top : _ ∈ (⊤ : Submodule ℂ V)) hx).mem hp⟩

lemma unique_top (hr : Rational E) (h : x ∈ isotype E μ) (ht : x ∈ highest E ν)
    (hn : x ≠ 0) : ν = μ :=
  top_in_part (P := fun a ↦ a = μ) (S := ⊤) (ν := ν) (x := x) hr
    (iso_le (μ := μ) (P := fun a ↦ a = μ) hr rfl h) ht hn

lemma complement (hr : Rational E) (μ : Dominant p q) :
    IsCompl (isotype E μ) (part E ⊤ (fun ν ↦ μ ≠ ν)) := by
  constructor
  · rw [disjoint_iff]
    by_contra hn
    obtain ⟨ν,v,⟨hv,hw⟩,ht,hne⟩ := top_exists (S := isotype E μ ⊓ part E ⊤ (fun ν ↦ μ ≠ ν)) hr
      (fun i j e y hy ↦ ⟨isotype_stable E μ i j e y hy.1,part_stable hr i j e y hy.2⟩) hn
    exact top_in_part hr hw ht hne (unique_top hr hv ht hne).symm
  · rw [codisjoint_iff]
    apply top_unique
    have hs : Stable E (⊤ : Submodule ℂ V) := fun _ _ _ _ _ ↦ mem_top
    apply le_trans (span_all hr hs)
    refine span_le.mpr ?_
    rintro v ⟨ν,_,r,h⟩
    by_cases e : μ = ν
    · subst ν
      apply mem_sup_left
      exact part_le (isotype_stable E μ) (P := fun a ↦ a = μ)
        (fun _ he ↦ he ▸ inf_le_right.trans (highest_le _ _)) (h.mem rfl)
    · exact mem_sup_right (h.mem e)

lemma word_iso (h : Word E S μ r x) : x ∈ isotype E μ := by
  induction h with
  | top _ ht => exact highest_le _ _ ht
  | lower e _ _ ih => exact isotype_stable _ _ _ _ (same_row e).symm _ ih

def proj (hr : Rational E) (μ : Dominant p q) :=
  Submodule.projection _ _ (complement hr μ)

lemma fix (hr : Rational E) (h : x ∈ isotype E μ) : proj hr μ x = x :=
  projection_apply_left (complement hr μ) ⟨x,h⟩

lemma vanish (hr : Rational E) (ne : μ ≠ ν) (h : x ∈ isotype E ν) : proj hr μ x = 0 :=
  projection_apply_right (complement hr μ) ⟨x,iso_le hr ne h⟩

lemma by_iso (hr : Rational E) (W : Submodule ℂ V) (h : ∀ μ, isotype E μ ≤ W) :
    ∀ x, x ∈ W := by
  have hs : Stable E (⊤ : Submodule ℂ V) := fun _ _ _ _ _ ↦ mem_top
  have ht : part E ⊤ (fun _ ↦ True) ≤ W := by
    refine span_le.mpr ?_
    rintro v ⟨μ,_,r,hv⟩; exact h μ (word_iso hv)
  exact fun x ↦ ht (span_all hr hs mem_top)

lemma equiv (hr : Rational E) (μ : Dominant p q) : Intertwines E E (proj hr μ) := by
  rintro ⟨⟨i,j⟩,e⟩ x
  suffices ∀ y, y ∈ LinearMap.ker ((proj hr μ).comp (E i j) - (E i j).comp (proj hr μ)) from
    sub_eq_zero.mp (this x)
  apply by_iso hr
  intro ν y hy
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  have hw := isotype_stable E ν i j e y hy
  by_cases en : μ = ν
  · subst ν; rw [fix hr hw,fix hr hy,sub_self]
  · rw [vanish hr en hw,vanish hr en hy,map_zero,sub_self]

lemma preserves (hr : Rational E) (μ : Dominant p q) (hs : Stable E S) (hx : x ∈ S) :
    proj hr μ x ∈ S := by
  have ht : part E S (fun _ ↦ True) ≤ S.comap (proj hr μ) := by
    refine span_le.mpr ?_
    rintro v ⟨ν,_,r,hv⟩
    change proj hr μ v ∈ S
    by_cases he : μ = ν
    · subst ν
      rw [fix hr (word_iso hv)]
      exact part_le hs (P := fun _ ↦ True) (fun _ _ ↦ inf_le_left) (hv.mem trivial)
    · rw [vanish hr he (word_iso hv)]; exact zero_mem _
  exact ht (span_all hr hs hx)

lemma expand (hr : Rational E) (x : V) :
    ∃ t : Finset (Dominant p q), ∀ s : Finset (Dominant p q), t ⊆ s →
      ∑ μ ∈ s, proj hr μ x = x := by
  classical
  have hs : Stable E (⊤ : Submodule ℂ V) := fun _ _ _ _ _ ↦ mem_top
  have hx : x ∈ span ℂ (atoms E ⊤ (fun _ ↦ True)) := span_all hr hs mem_top
  induction hx using span_induction with
  | mem y hy =>
    obtain ⟨μ,_,r,h⟩ := hy
    refine ⟨{μ},fun s he ↦ ?_⟩
    rw [sum_eq_single_of_mem μ (he (mem_singleton_self _))
      (fun _ _ hn ↦ vanish hr hn (word_iso h)),fix hr (word_iso h)]
  | zero => exact ⟨∅,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨t,ht⟩ := hx
    obtain ⟨u,hu⟩ := hy
    refine ⟨t ∪ u,fun s he ↦ ?_⟩
    simp only [map_add,sum_add_distrib,ht s (subset_union_left.trans he),
      hu s (subset_union_right.trans he)]
  | smul a y _ hy =>
    obtain ⟨t,ht⟩ := hy
    exact ⟨t,fun s he ↦ by simp only [map_smul,← smul_sum,ht s he]⟩

theorem resolution (h : Rational E) : Nonempty (Resolution E) := by
  refine ⟨⟨proj h,equiv h,fun μ _ hs _ ↦ preserves h μ hs,?_,fun _ _ ↦ fix h,
    fun _ _ e _ ↦ vanish h e,?_,expand h⟩⟩
  · intro μ x
    exact Submodule.projection_apply_mem (complement h μ) x
  · intro μ S hs hi hn
    obtain ⟨ν,x,hx,ht,hne⟩ := top_exists h hs hn
    obtain rfl := unique_top h (hi hx) ht hne
    exact ⟨x,hx,ht,hne⟩

end Upq.Compact.Split


namespace Upq.External
open Upq.Compact
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Complete reducibility of locally finite rational representations
of a product of general linear groups in characteristic zero. -/
theorem compactResolution {E : Action p q V} (h : Rational E) : Nonempty (Resolution E) :=
  Split.resolution h

end Upq.External
