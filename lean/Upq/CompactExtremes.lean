import Upq.CompactResolution

/-! # Coordinate bounds and highest weight lines -/

noncomputable section
namespace Upq.Compact
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Action p q V}

variable {μ : Dominant p q}

namespace Split
open Submodule Finset
variable {x : V} {r : Row p q}

lemma span_words (hr : Rational E) (hi : isotype E μ = ⊤) (x : V) :
    x ∈ span ℂ (atoms E ⊤ (fun ν ↦ ν = μ)) :=
  iso_le (P := fun ν ↦ ν = μ) hr rfl (hi.symm ▸ (mem_top : x ∈ (⊤ : Submodule ℂ V)))

lemma on_weight (hr : Rational E) (hi : isotype E μ = ⊤) (h : wt E r x) (hn : x ≠ 0) :
    ∃ y, Word E ⊤ μ r y := by
  have hm := weight_part (fun i ↦ E i i) (a := fun i ↦ (r i : ℂ))
    (by rintro y ⟨ν,_,s,hy⟩; exact ⟨fun i ↦ (s i : ℂ),hy.weight hr⟩)
    (span_words hr hi x) h
  by_contra he
  apply hn
  refine (show span ℂ _ ≤ (⊥ : Submodule ℂ V) from ?_) hm
  refine span_le.mpr ?_
  rintro y ⟨⟨ν,rfl,s,hy⟩,hz⟩
  by_cases hny : y = 0
  · rw [hny]; exact zero_mem _
  have := unique_weight hny (hy.weight hr) (show wt E r y from hz)
  subst s
  exact (he ⟨_,hy⟩).elim

lemma extreme (i : Index p q) : ∃ a b : Index p q, sign i = sign a ∧ sign i = sign b ∧
    (∀ j, Precedes j a → j = a) ∧ (∀ j, Precedes b j → j = b) := by
  rcases i with i|i
  · have hi : 0 < p := Nat.zero_lt_of_lt i.isLt
    refine ⟨.inl ⟨0,hi⟩,.inl ⟨p-1,by omega⟩,rfl,rfl,?_,?_⟩
    · rintro (j|j) h
      · change j.val ≤ 0 at h; congr 1; apply Fin.ext; simp only; omega
      · exact h.elim
    · rintro (j|j) h
      · change p-1 ≤ j.val at h; congr 1; apply Fin.ext; simp only; omega
      · exact h.elim
  · have hi : 0 < q := Nat.zero_lt_of_lt i.isLt
    refine ⟨.inr ⟨0,hi⟩,.inr ⟨q-1,by omega⟩,rfl,rfl,?_,?_⟩
    · rintro (j|j) h
      · exact h.elim
      · change j.val ≤ 0 at h; congr 1; apply Fin.ext; simp only; omega
    · rintro (j|j) h
      · exact h.elim
      · change q-1 ≤ j.val at h; congr 1; apply Fin.ext; simp only; omega

lemma boundary (hr : Rational E) (hi : isotype E μ = ⊤) (h : wt E r x) (hn : x ≠ 0)
    {a b : Index p q} (ha : ∀ j, Precedes j a → j = a) (hb : ∀ j, Precedes b j → j = b) :
    r a ≤ entry μ.val a ∧ entry μ.val b ≤ r b := by
  obtain ⟨y,hy⟩ := on_weight hr hi h hn
  clear h hn
  induction hy with
  | top => exact ⟨le_rfl,le_rfl⟩
  | @lower i j e ne r v _ ih =>
    have na : a ≠ j := by rintro rfl; exact ne (ha _ e)
    have nb : b ≠ i := by rintro rfl; exact ne (hb _ e).symm
    simp only [moveBy,if_neg na,if_neg nb]
    split_ifs <;> constructor <;> linarith [ih.1,ih.2]

lemma reflect (hr : Rational E) (hw : wt E r x) (hn : x ≠ 0) {i j : Index p q}
    (e : sign i = sign j) (h : E i j x = 0) :
    ∃ y s, wt E s y ∧ y ≠ 0 ∧ s i = r j ∧ s j = r i := by
  by_cases ne : i = j
  · subst j; exact ⟨_,_,hw,hn,rfl,rfl⟩
  obtain ⟨k,hk,hnk⟩ := hr.primitive_string hn e ne (hw i) (hw j) h
  have ht (a : ℕ) : ∃ s, wt E s ((E j i ^ a) x) ∧ s i = r i - a ∧ s j = r j + a := by
    induction a with
    | zero => exact ⟨r,hw,by simp,by simp⟩
    | succ a ih =>
      obtain ⟨s,hs,hi,hj⟩ := ih
      rw [pow_succ',Module.End.mul_apply]
      exact ⟨_,shift hr hs e.symm,by simp [moveBy,ne,hi]; ring,
        by simp [moveBy,Ne.symm ne,hj]; ring⟩
  obtain ⟨s,hs,hi,hj⟩ := ht k
  exact ⟨_,s,hs,hnk,by linarith,by linarith⟩

lemma bounds [FiniteDimensional ℂ V] (hr : Rational E) (hi : isotype E μ = ⊤)
    (h : wt E r x) (hn : x ≠ 0) (i : Index p q) :
    (∀ u : ℝ, (∀ j, sign i = sign j → entry μ.val j ≤ u) → r i ≤ u) ∧
    (∀ l : ℝ, (∀ j, sign i = sign j → l ≤ entry μ.val j) → l ≤ r i) := by
  let A := {s : Row p q | ∃ v, wt E s v ∧ v ≠ 0}
  have ha : r ∈ A := ⟨x,h,hn⟩
  have fin : A.Finite := by
    have ht (j) : {t : ℝ | (E j j).HasEigenvalue (t : ℂ)}.Finite :=
      (E j j).finite_hasEigenvalue.preimage Complex.ofReal_injective.injOn
    refine (Set.Finite.pi' ht).subset ?_
    rintro s ⟨v,hv,hne⟩ j
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hv j),hne⟩)
  obtain ⟨a,b,e,f,ha',hb'⟩ := extreme i
  constructor
  · intro u hu
    obtain ⟨s,⟨v,hv,hne⟩,hm⟩ := Set.exists_max_image A (fun t ↦ t i) fin ⟨_,ha⟩
    have hk : E i a v = 0 ∨ i = a := by
      by_cases he : i = a
      · exact Or.inr he
      left; by_contra hz
      have := hm _ ⟨_,shift hr hv e,hz⟩
      simp [moveBy,he] at this; linarith
    apply (hm _ ha).trans
    apply le_trans _ (hu a e)
    rcases hk with hk|rfl
    · obtain ⟨y,t,hy,hny,_,he⟩ := reflect hr hv hne e hk
      rw [← he]; exact (boundary hr hi hy hny ha' hb').1
    exact (boundary hr hi hv hne ha' hb').1
  · intro l hl
    obtain ⟨s,⟨v,hv,hne⟩,hm⟩ := Set.exists_min_image A (fun t ↦ t i) fin ⟨_,ha⟩
    apply le_trans (hl b f)
    apply le_trans _ (hm _ ha)
    by_cases he : i = b
    · subst b; exact (boundary hr hi hv hne ha' hb').2
    have hk : E b i v = 0 := by
      by_contra hz
      have := hm _ ⟨_,shift hr hv f.symm,hz⟩
      simp [moveBy,he] at this; linarith
    obtain ⟨y,t,hy,hny,heq,_⟩ := reflect hr hv hne f.symm hk
    rw [← heq]; exact (boundary hr hi hy hny ha' hb').2


def Cyclic (E : Action p q V) (x : V) :=
  ∀ S : Submodule ℂ V, Stable E S → x ∈ S → S = ⊤

lemma line (hr : Rational E) (hc : Cyclic E x) (ht : x ∈ highest E μ)
    {y : V} (hy : wt E (entry μ.val) y) : ∃ a : ℂ, a • x = y := by
  let P := fun ν ↦ ν = μ
  let S := ℂ ∙ x
  have he : part E S P = ⊤ :=
    hc _ (part_stable hr) ((Word.top (mem_span_singleton_self x) ht).mem rfl)
  have hm := weight_part (fun i ↦ E i i) (a := fun i ↦ (entry μ.val i : ℂ))
    (A := atoms E S P) (by rintro v ⟨ν,_,s,hv⟩; exact ⟨fun i ↦ (s i : ℂ),hv.weight hr⟩)
    (show y ∈ part E S P by rw [he]; trivial) hy
  apply mem_span_singleton.mp
  refine (show span ℂ _ ≤ S from ?_) hm
  rintro v hv
  revert v hv
  refine span_le.mpr ?_
  rintro v ⟨⟨ν,hν,s,hv⟩,hz⟩
  change ν = μ at hν
  subst ν
  by_cases e : v = 0
  · rw [e]; exact zero_mem _
  have hs := unique_weight e (hv.weight hr) (show wt E (entry μ.val) v from hz)
  have ht' : test μ μ (entry μ.val) ≤ test μ μ s := le_of_eq (congrArg _ hs.symm)
  clear hz hs e
  cases hv with
  | top h _ => exact h
  | @lower i j h ne r w hw =>
    have hu := test_lt μ μ (moveBy r j i) h ne
    rw [show moveBy (moveBy r j i) i j = r by funext k; unfold moveBy; ring] at hu
    exact ((ht'.trans_lt hu).not_ge ((hw.bound μ).elim
      (fun e ↦ le_of_eq (congrArg _ e)) le_of_lt)).elim

lemma coefficient (hr : Rational E) (ht : x ∈ highest E μ) (hn : x ≠ 0) :
    ∃ f : Module.Dual ℂ V, f x = 1 ∧
      ∀ i y, f (E i i y) = (entry μ.val i : ℂ) * f y := by
  let S := span ℂ {z | ∃ a : Index p q → ℂ, (∀ i, E i i z = a i • z) ∧
    a ≠ fun i ↦ (entry μ.val i : ℂ)}
  have hx : S.mkQ x ≠ 0 := by
    intro h
    have hm := weight_part (fun i ↦ E i i) (a := fun i ↦ (entry μ.val i : ℂ))
      (by rintro v ⟨a,ha,_⟩; exact ⟨a,ha⟩)
      (show x ∈ S from (Submodule.Quotient.mk_eq_zero S).mp h) (top_wt ht)
    apply hn
    refine (show span ℂ _ ≤ (⊥ : Submodule ℂ V) from ?_) hm
    refine span_le.mpr ?_
    rintro y ⟨⟨a,ha,he⟩,hy⟩
    by_contra hy'
    exact he (funext fun i ↦ smul_left_injective ℂ (show y ≠ 0 from hy') ((ha i).symm.trans (hy i)))
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let f := g.comp S.mkQ
  refine ⟨f,hg,fun i y ↦ ?_⟩
  have hy := hr.integral y
  induction hy using span_induction with
  | mem z hz =>
    obtain ⟨a,ha⟩ := hz
    rw [ha,map_smul,smul_eq_mul]
    by_cases he : (fun j ↦ (a j : ℂ)) = fun j ↦ (entry μ.val j : ℂ)
    · rw [show (a i : ℂ) = _ from congrFun he i]
    have hm : z ∈ S := subset_span ⟨_,ha,he⟩
    have hz : S.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hm
    simp [f,hz]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add,map_add,map_add,hu,hv,mul_add]
  | smul c v _ ih => rw [map_smul,map_smul,map_smul,ih,smul_eq_mul,smul_eq_mul,mul_left_comm]

end Split
end Upq.Compact
