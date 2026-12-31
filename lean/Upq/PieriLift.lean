import Upq.PieriRow

/-! # One-box lifts on either row of a product -/

noncomputable section
namespace Upq.Compact
open PieriFormula TensorPair
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Action p q V} {μ ν : Dominant p q} {S : Submodule ℂ V}

private theorem liftRow (b : Bool) (hr : Rational E) (hs : Stable E S)
    {m : ℕ} (f : Fin m → Index p q) (hf : Function.Injective f)
    (hsign : ∀ i j, sign (f i) = sign (f j))
    (hpre : ∀ i j, i ≤ j → Precedes (f i) (f j))
    (hcases : ∀ i j, Precedes i j →
      (∃ a c, a ≤ c ∧ i = f a ∧ j = f c) ∨ (∀ a, i ≠ f a ∧ j ≠ f a))
    (t : Fin m) (he : ν.val = singleChange μ.val (f t) (dir b))
    {v : V} (hv : v ∈ weightSpace E μ S) :
    ∃ x ∈ weightSpace (tensor b E) ν (copies (Index p q) S), x (f t) = v := by
  classical
  let F := fun i j ↦ E (f i) (f j)
  let α := fun i ↦ entry μ.val (f i)
  let β := fun i ↦ entry ν.val (f i)
  have ht : Top F α v := by
    refine ⟨fun i ↦ ?_,fun i j hij ↦ ?_⟩
    · simpa [F,α] using hv.1 _ _ (hpre i i le_rfl)
    · simpa [F,hf.ne hij.ne] using hv.1 _ _ (hpre i j hij.le)
  have hb : PieriFormula.Bracket F := by
    intro i j k l x
    simpa only [F,hf.eq_iff] using hr.bracket _ _ _ _ (hsign i j) (hsign k l) x
  let T : Submodule ℂ V :=
    { carrier := {w | ∀ i j, Precedes i j → (∀ a, i ≠ f a ∧ j ≠ f a) →
        E i j w = (if i = j then (entry μ.val i : ℂ) else 0) • w}
      zero_mem' := by intros i j _ _; rw [map_zero,smul_zero]
      add_mem' := by
        intro x y hx hy i j hij ha
        rw [map_add,hx _ _ hij ha,hy _ _ hij ha,smul_add]
      smul_mem' := by
        intro c x hx i j hij ha
        rw [map_smul,hx _ _ hij ha,smul_comm] }
  have hst (k l) : ∀ w ∈ S ⊓ T, F k l w ∈ S ⊓ T := by
    intro w hw
    refine ⟨hs _ _ (hsign k l) _ hw.1,?_⟩
    intro i j hij ha
    have e := hr.bracket _ _ _ _ (same_row hij) (hsign k l) w
    rw [if_neg (ha k).2,if_neg (ha l).1,sub_zero,hw.2 _ _ hij ha,map_smul] at e
    exact sub_eq_zero.mp e
  have hβ : Antitone β := fun i j h ↦ entry_antitone ν (hpre i j h)
  obtain ⟨u,hu,hmem,heq⟩ := PieriFormula.lift b hb ht
    (show v ∈ S ⊓ T from ⟨hv.2,fun i j h _ ↦ hv.1 i j h⟩) hst hβ (t := t)
    (by intro i; simp [β,α,he,singleChange_entry,hf.eq_iff])
  let x := fun k ↦ if h : ∃ i, f i = k then u h.choose else 0
  have xapp (i) : x (f i) = u i := by
    have hh : ∃ a, f a = f i := ⟨i,rfl⟩
    rw [show x (f i) = _ from dif_pos hh,hf hh.choose_spec]
  refine ⟨x,⟨?_,?_⟩,(xapp t).trans heq⟩
  · intro i j hij
    funext k
    by_cases h : ∃ a, f a = k
    · obtain ⟨a,rfl⟩ := h
      rcases hcases i j hij with ⟨r,s,hrs,rfl,rfl⟩|ha
      · have eq : tensor b F r s u = (if r = s then (β r : ℂ) else 0) • u := by
          rcases hrs.eq_or_lt with rfl|e
          · rw [if_pos rfl,hu.diag]
          · rw [if_neg e.ne,hu.kill _ _ e,zero_smul]
        cases b <;> simpa only [tensor,Bool.false_eq_true,↓reduceIte,dual_apply,defining_apply,hf.eq_iff,
          Pi.smul_apply,xapp,F,β] using congrFun eq a
      · have ee : entry ν.val i = entry μ.val i := by
          rw [he,singleChange_entry,if_neg (ha t).1,add_zero]
        cases b <;> simp [tensor,Ne.symm (ha a).1,Ne.symm (ha a).2,xapp,ee,(hmem a).2 i j hij ha]
    · have hz : x k = 0 := dif_neg h
      rcases hcases i j hij with ⟨r,s,_,rfl,rfl⟩|ha
      · have h₁ : k ≠ f r := fun e ↦ h ⟨_,e.symm⟩
        have h₂ : k ≠ f s := fun e ↦ h ⟨_,e.symm⟩
        cases b <;> simp [tensor,hz,h₁,h₂]
      · have hx (z) (hz : ∀ a, z ≠ f a) : x z = 0 :=
          dif_neg (by rintro ⟨a,e⟩; exact hz a e.symm)
        cases b <;> simp [tensor,hz,hx i (fun a ↦ (ha a).1),hx j (fun a ↦ (ha a).2)]
  · intro k
    unfold x
    split
    · exact (hmem _).1
    · exact S.zero_mem

theorem liftAt (b : Bool) (hr : Rational E) (hs : Stable E S)
    {t : Index p q} (he : ν.val = singleChange μ.val t (dir b)) {v : V}
    (hv : v ∈ weightSpace E μ S) :
    ∃ x ∈ weightSpace (tensor b E) ν (copies (Index p q) S), x t = v := by
  cases t with
  | inl t =>
    refine liftRow b hr hs Sum.inl Sum.inl_injective (fun _ _ ↦ rfl) (fun _ _ h ↦ h) ?_ t he hv
    rintro (i|i) (j|j) h
    · exact .inl ⟨i,j,h,rfl,rfl⟩
    · exact False.elim h
    · exact False.elim h
    · exact .inr (by simp)
  | inr t =>
    refine liftRow b hr hs Sum.inr Sum.inr_injective (fun _ _ ↦ rfl) (fun _ _ h ↦ h) ?_ t he hv
    rintro (i|i) (j|j) h
    · exact .inr (by simp)
    · exact False.elim h
    · exact False.elim h
    · exact .inl ⟨i,j,h,rfl,rfl⟩

end Upq.Compact
