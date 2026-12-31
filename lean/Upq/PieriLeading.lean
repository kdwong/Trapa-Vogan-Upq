import Upq.PieriRow
import Upq.CompactPrimitive

/-! # The first nonzero coefficient in the one-box rules

Tau Ceti's least-index argument applies to each row. For the defining
representation one takes the greatest index instead.
-/

noncomputable section
namespace Upq.Compact
open PieriFormula TensorPair
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Action p q V} {μ ν : Dominant p q} {S : Submodule ℂ V}

def UniqueTop (E : Action p q V) (μ : Dominant p q) (S : Submodule ℂ V) :=
  ∀ (α : Dominant p q) (x : V), x ∈ S → x ≠ 0 → x ∈ highest E α → α = μ

theorem Pure.uniqueTop (h : Pure E μ S) (r : Resolution E) : UniqueTop E μ S := by
  intro α x hx hn ht
  by_contra he
  exact hn ((r.fixed μ x (h.2 hx)).symm.trans (r.other μ α (Ne.symm he) x (highest_le _ _ ht)))

private def pos (b : Bool) : Index p q → ℕ :=
  Sum.elim (fun i ↦ if b then i.val else i.rev.val) (fun i ↦ if b then i.val else i.rev.val)

private theorem pos_lt {i j : Index p q} (h : Precedes i j) (hn : i ≠ j) :
    pos true i < pos true j ∧ pos false j < pos false i := by
  rcases i with i|i <;> rcases j with j|j <;> try exact False.elim h
  all_goals
    change i ≤ j at h
    have e := h.lt_of_ne (fun e ↦ hn (by rw [e]))
    exact ⟨e,Fin.rev_lt_rev.mpr e⟩

theorem leading (b : Bool) (hr : Rational E) (hu : UniqueTop E μ S)
    {x : Index p q → V}
    (hx : x ∈ weightSpace (tensor b E) ν (copies (Index p q) S)) (hn : x ≠ 0) :
    ∃ t, ν.val = singleChange μ.val t (dir b) ∧ x t ≠ 0 ∧ x t ∈ weightSpace E μ S := by
  classical
  let A := {i | x i ≠ 0}
  have ha : A.Nonempty := Function.ne_iff.mp hn
  obtain ⟨t,ht,hmin⟩ := Set.exists_min_image A (pos b) (Set.toFinite _) ha
  have hz (i) (h : pos b i < pos b t) : x i = 0 :=
    Classical.byContradiction fun e ↦ h.not_ge (hmin _ e)
  let α := singleChange ν.val t (-dir b)
  have hw (i) : E i i (x t) = (entry α i : ℂ) • x t := by
    have H := congrFun (hx.1 i i (by cases i <;> exact le_rfl)) t
    unfold α; rw [singleChange_entry]
    by_cases e : t = i
    · subst i
      cases b <;> simp [tensor,dir,add_smul] at H ⊢ <;> rw [← H] <;> abel
    · cases b <;> simpa [tensor,dir,e,Ne.symm e] using H
  have hk (i j) (h : Precedes i j) (ne : i ≠ j) : E i j (x t) = 0 := by
    have H := congrFun (hx.1 i j h) t
    obtain ⟨hp,hm⟩ := pos_lt h ne
    cases b
    · by_cases e : t = i
      · subst t; simpa [tensor,ne,hz _ hm] using H
      · simpa [tensor,ne,e] using H
    · by_cases e : t = j
      · subst t; simpa [tensor,ne,hz _ hp] using H
      · simpa [tensor,ne,e] using H
  have hd : α.IsDominantIntegral := by
    apply singleChange_dominant
    intro i j hij
    by_cases e : i = j
    · subst j; exact le_rfl
    have hl := hr.primitive_le ht (same_row hij) e (hw i) (hw j) (hk i j hij e)
    simpa only [α,singleChange_entry] using hl
  have hx' : x t ∈ highest E (⟨α,hd⟩ : Dominant p q) := by
    intro i j hij
    by_cases e : i = j
    · subst j; rw [if_pos rfl]; exact hw _
    · rw [if_neg e,zero_smul]; exact hk _ _ hij e
  have he := hu _ (x t) (hx.2 t) ht hx'
  subst μ
  refine ⟨t,entry_injective ?_,ht,hx',hx.2 t⟩
  funext i
  change entry ν.val i = entry (singleChange α t _) i
  simp only [α,singleChange_entry,Int.cast_neg]
  split <;> ring

theorem leading_at (b : Bool) (hr : Rational E) (hu : UniqueTop E μ S)
    {x : Index p q → V} {t : Index p q} (he : ν.val = singleChange μ.val t (dir b))
    (hx : x ∈ weightSpace (tensor b E) ν (copies (Index p q) S)) :
    x t ∈ weightSpace E μ S ∧ (x t = 0 → x = 0) := by
  by_cases hn : x = 0
  · subst x; exact ⟨Submodule.zero_mem _,fun _ ↦ rfl⟩
  obtain ⟨s,hs,hs₀,hw⟩ := leading b hr hu hx hn
  have e : s = t := by
    by_contra h
    have hh := congrArg (fun a ↦ entry a s) (hs.symm.trans he)
    cases b <;> simp [singleChange_entry,h,dir] at hh
  subst s
  exact ⟨hw,fun e ↦ (hs₀ e).elim⟩

end Upq.Compact
