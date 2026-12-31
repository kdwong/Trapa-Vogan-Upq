import Upq.CompactQuotient

/-! # Separation of highest weights by the quadratic Casimir -/

noncomputable section
open Finset Submodule
namespace Upq.Compact.Split
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Action p q V} {S W : Submodule ℂ V} {x : V}

/- The row calculation generalizes CompactCasimir and CasimirHighest to actions
without an invariant Hermitian form. -/
section Casimir
variable {n : ℕ} (A : Fin n → Fin n → Module.End ℂ V)
def quad : Module.End ℂ V := ∑ i, ∑ j, A i j * A j i

lemma quad_apply (v : V) : quad A v = ∑ i, ∑ j, A i j (A j i v) := by
  simp only [quad,LinearMap.sum_apply,Module.End.mul_apply]

lemma central (br : ∀ a b i j v, A a b (A i j v) - A i j (A a b v) =
    (if b = i then A a j v else 0) - (if a = j then A i b v else 0))
    (a b : Fin n) (v : V) : A a b (quad A v) = quad A (A a b v) := by
  have ht (i j : Fin n) :
      A a b (A i j (A j i v)) - A i j (A j i (A a b v)) =
        (if b = i then A a j (A j i v) else 0) -
        (if a = j then A i b (A j i v) else 0) +
        ((if b = j then A i j (A a i v) else 0) -
        (if a = i then A i j (A j b v) else 0)) := by
    rw [sub_eq_iff_eq_add.mp (br a b i j _),
      sub_eq_iff_eq_add.mp (br a b j i v),map_add,map_sub]
    split_ifs <;> (try simp only [map_zero]) <;> abel
  apply sub_eq_zero.mp
  simp only [quad_apply,map_sum,← sum_sub_distrib]
  simp only [ht,sum_add_distrib,sum_sub_distrib,sum_ite_eq,sum_ite_irrel,
    mem_univ,if_true,sum_const_zero]
  abel

lemma away (T : Module.End ℂ V) (h : ∀ i j v, T (A i j v) = A i j (T v)) (v : V) :
    T (quad A v) = quad A (T v) := by simp only [quad_apply,map_sum,h]

def coeff (i : Fin n) : ℝ := n - 1 - 2 * (i.val : ℝ)
lemma quad_top (br : ∀ i j v, A i j (A j i v) - A j i (A i j v) = A i i v - A j j v)
    (r : Fin n → ℝ) (hd : ∀ i, A i i x = (r i : ℂ) • x)
    (hk : ∀ i j, i < j → A i j x = 0) :
    quad A x = ((∑ i, r i * (r i + coeff i) : ℝ) : ℂ) • x := by
  have ht (i j : Fin n) :
      A i j (A j i x) = (if i = j then ((r i : ℂ) * r i) • x else 0) +
        (if i < j then ((r i : ℂ) - r j) • x else 0) := by
    rcases lt_trichotomy i j with hij|hij|hij
    · have hb := br i j x
      rw [hk _ _ hij,map_zero,sub_zero,hd,hd,← sub_smul] at hb
      rw [if_neg hij.ne,if_pos hij,zero_add,hb]
    · subst j; simp only [ite_true,lt_self_iff_false,if_false,add_zero,hd,map_smul,smul_smul]
    · rw [hk j i hij,map_zero,if_neg hij.ne',if_neg hij.not_gt,add_zero]
  have ha (i : Fin n) : (∑ j, if i < j then (r i : ℂ) else 0) =
      ((n : ℂ)-1-i.val) * r i := by
    have hn := i.isLt
    rw [← sum_filter,show univ.filter (fun j ↦ i < j) = Ioi i by ext; simp,sum_const,
      Fin.card_Ioi,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  have hb (j : Fin n) : (∑ i, if i < j then (r j : ℂ) else 0) = (j.val : ℂ) * r j := by
    rw [← sum_filter,show univ.filter (fun i ↦ i < j) = Iio j by ext; simp,sum_const,
      Fin.card_Iio,nsmul_eq_mul]
  simp only [quad_apply,ht,← ite_smul,← zero_smul ℂ x,← add_smul,← sum_smul]
  have step (i j : Fin n) : (if i < j then ((r i : ℂ)-r j) else 0) =
      (if i < j then (r i : ℂ) else 0) - (if i < j then (r j : ℂ) else 0) := by split <;> simp
  congr 1
  simp only [step,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,ha]
  rw [sum_comm (f := fun i j ↦ if i < j then (r j : ℂ) else 0)]
  simp only [hb,← sum_sub_distrib,← sum_add_distrib,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  simp only [coeff]
  push_cast
  ring
end Casimir

def cas (E : Action p q V) := quad (fun i j ↦ E (.inl i) (.inl j)) +
  quad (fun i j ↦ E (.inr i) (.inr j))

def bias : Row p q := Sum.elim coeff coeff
def value (r : Row p q) : ℝ := ∑ i, r i * (r i + bias i)

lemma commute_cas (hr : Rational E) (a b : Index p q) (h : sign a = sign b) (v : V) :
    E a b (cas E v) = cas E (E a b v) := by
  rw [cas,LinearMap.add_apply,LinearMap.add_apply,map_add]
  rcases a with a|a <;> rcases b with b|b <;> try norm_num [sign] at h
  · congr 1
    · refine central (fun i j ↦ E (.inl i) (.inl j)) ?_ a b v; intro a b i j y
      simpa using hr.bracket (.inl a) (.inl b) (.inl i) (.inl j) rfl rfl y
    · apply away; intro i j y
      apply sub_eq_zero.mp
      rw [hr.bracket (.inl a) (.inl b) (.inr i) (.inr j) rfl rfl]; simp
  · congr 1
    · apply away; intro i j y
      apply sub_eq_zero.mp
      rw [hr.bracket (.inr a) (.inr b) (.inl i) (.inl j) rfl rfl]; simp
    · refine central (fun i j ↦ E (.inr i) (.inr j)) ?_ a b v; intro a b i j y
      simpa using hr.bracket (.inr a) (.inr b) (.inr i) (.inr j) rfl rfl y

lemma cas_top (hr : Rational E) {r : Row p q} (hd : wt E r x)
    (hk : ∀ i j, Precedes i j → i ≠ j → E i j x = 0) :
    cas E x = (value r : ℂ) • x := by
  rw [cas,LinearMap.add_apply,value,Fintype.sum_sum_type,Complex.ofReal_add,add_smul]
  congr 1
  · apply quad_top _ _ (fun i ↦ r (.inl i)) (fun i ↦ hd _)
    · intro i j e; exact hk _ _ e.le (fun h ↦ e.ne (Sum.inl.inj h))
    · intro i j y; rw [hr.bracket (.inl i) (.inl j) (.inl j) (.inl i) rfl rfl]; simp
  · apply quad_top _ _ (fun i ↦ r (.inr i)) (fun i ↦ hd _)
    · intro i j e; exact hk _ _ e.le (fun h ↦ e.ne (Sum.inr.inj h))
    · intro i j y; rw [hr.bracket (.inr i) (.inr j) (.inr j) (.inr i) rfl rfl]; simp

variable {μ ν : Dominant p q} {r : Row p q}

lemma top_wt (h : x ∈ highest E μ) : wt E (entry μ.val) x := by
  intro i; rw [h i i (by cases i <;> exact le_rfl),if_pos rfl]

lemma top_kill (h : x ∈ highest E μ) (i j) (e : Precedes i j) (ne : i ≠ j) :
    E i j x = 0 := by rw [h _ _ e,if_neg ne,zero_smul]

/-- A vector obtained by a word in the strictly lower triangular matrix units. -/
inductive Word (E : Action p q V) (S : Submodule ℂ V) (μ : Dominant p q) : Row p q → V → Prop
  | top {v} (hs : v ∈ S) (ht : v ∈ highest E μ) : Word E S μ (entry μ.val) v
  | lower {i j : Index p q} (e : Precedes i j) (ne : i ≠ j) {r v}
      (h : Word E S μ r v) : Word E S μ (moveBy r j i) (E j i v)

lemma Word.weight (hr : Rational E) (h : Word E S μ r x) : wt E r x := by
  induction h with
  | top _ ht => exact top_wt ht
  | lower e _ _ ih => exact shift hr ih (same_row e).symm

lemma Word.scalar (hr : Rational E) (h : Word E S μ r x) :
    cas E x = (value (entry μ.val) : ℂ) • x := by
  induction h with
  | top _ ht => exact cas_top hr (top_wt ht) (top_kill ht)
  | lower e _ _ ih => rw [← commute_cas hr _ _ (same_row e).symm,ih,map_smul]

def test (μ ν : Dominant p q) (r : Row p q) : ℝ :=
  ∑ i, (entry μ.val i + entry ν.val i + bias i) * r i

lemma test_lt (μ ν : Dominant p q) (r : Row p q) {i j : Index p q}
    (e : Precedes i j) (ne : i ≠ j) :
    test μ ν r < test μ ν (moveBy r i j) := by
  have hb : bias j < bias i := by
    have hl := idx_lt e ne
    rcases i with i|i <;> rcases j with j|j <;> try exact False.elim e
    all_goals
      simp only [idx,bias,Sum.elim_inl,Sum.elim_inr,coeff] at *
      linarith [(show (i.val : ℝ) < j.val by exact_mod_cast hl)]
  simp only [test,moveBy,mul_sub,mul_add,mul_ite,mul_one,mul_zero,
    sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  linarith [entry_antitone μ e,entry_antitone ν e]

lemma Word.bound (ν : Dominant p q) (h : Word E S μ r x) :
    r = entry μ.val ∨ test μ ν r < test μ ν (entry μ.val) := by
  induction h with
  | top => exact .inl rfl
  | @lower i j e ne u v _ ih =>
    have hm : moveBy (moveBy u j i) i j = u := by
      funext k; unfold moveBy; ring
    have ht := test_lt μ ν (moveBy u j i) e ne
    rw [hm] at ht
    exact .inr (ht.trans_le (ih.elim (fun he ↦ le_of_eq (congrArg _ he)) le_of_lt))

lemma compare_value (μ ν : Dominant p q) :
    value (entry ν.val) < value (entry μ.val) ↔
    test μ ν (entry ν.val) < test μ ν (entry μ.val) := by
  have h : value (entry μ.val) - value (entry ν.val) =
      test μ ν (entry μ.val) - test μ ν (entry ν.val) := by
    simp only [value,test,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _; ring
  rw [← sub_pos,h,sub_pos]

def atoms (E : Action p q V) (S : Submodule ℂ V) (P : Dominant p q → Prop) : Set V :=
  {v | ∃ μ, P μ ∧ ∃ r, Word E S μ r v}
def part (E : Action p q V) (S : Submodule ℂ V) (P : Dominant p q → Prop) :=
  span ℂ (atoms E S P)

variable {P : Dominant p q → Prop}
lemma Word.mem (h : Word E S μ r x) (hp : P μ) : x ∈ part E S P :=
  subset_span ⟨μ,hp,r,h⟩

lemma part_le (h : Stable E W) (ht : ∀ μ, P μ → S ⊓ highest E μ ≤ W) : part E S P ≤ W := by
  refine span_le.mpr ?_
  rintro x ⟨μ,hp,r,hw⟩
  change x ∈ W
  induction hw with
  | top hs hx => exact ht μ hp ⟨hs,hx⟩
  | lower e _ _ ih => exact h _ _ (same_row e).symm _ ih

lemma part_stable (hr : Rational E) : Stable E (part E S P) := by
  have low {i j : Index p q} (e : Precedes i j) (ne : i ≠ j) :
      part E S P ≤ (part E S P).comap (E j i) := by
    refine span_le.mpr ?_
    rintro v ⟨μ,hp,r,h⟩
    exact (Word.lower e ne h).mem hp
  suffices ht : ∀ z ∈ atoms E S P, ∀ i j, sign i = sign j → E i j z ∈ part E S P by
    intro i j e x hx
    exact (show part E S P ≤ (part E S P).comap (E i j) from
      span_le.mpr fun z hz ↦ ht z hz i j e) hx
  rintro z ⟨μ,hp,r,h⟩
  induction h with
  | @top v hs ht =>
    intro i j e
    by_cases he : Precedes i j
    · rw [ht _ _ he]
      exact smul_mem _ _ ((Word.top hs ht).mem hp)
    · have hji : Precedes j i := by
        cases i <;> cases j <;> first | exact le_of_not_ge he | norm_num [sign] at e
      exact low hji (fun h ↦ he (h ▸ hji)) ((Word.top hs ht).mem hp)
  | @lower a b e ne r v _ ih =>
    intro i j hij
    have hab := (same_row e).symm
    rw [sub_eq_iff_eq_add.mp (hr.bracket _ _ _ _ hij hab v)]
    refine add_mem (sub_mem ?_ ?_) (low e ne (ih i j hij))
    · split
      · subst j; exact ih _ _ (hij.trans hab)
      · exact zero_mem _
    · split
      · subst i; exact ih _ _ (hab.trans hij)
      · exact zero_mem _

lemma unique_weight (hn : x ≠ 0) {s : Row p q} (h : wt E r x) (g : wt E s x) : r = s :=
  funext fun i ↦ Complex.ofReal_injective (smul_left_injective ℂ hn ((h i).symm.trans (g i)))

/-- A raised weight, or a different highest weight, can occur only
in constituents of strictly larger Casimir eigenvalue. -/
def bigger (E : Action p q V) (ν : Dominant p q) :=
  {x : V | ∃ b : ℝ, value (entry ν.val) < b ∧ cas E x = (b : ℂ) • x}

lemma larger (hr : Rational E) (hx : x ∈ part E S P) (hw : wt E r x)
    (ht : ∀ μ, P μ → test μ ν (entry ν.val) ≤ test μ ν r ∧
      (r = entry μ.val → test μ ν (entry ν.val) < test μ ν r)) :
    x ∈ span ℂ (bigger E ν) := by
  have h := weight_part (fun i ↦ E i i) (A := atoms E S P) (a := fun i ↦ (r i : ℂ))
    (by rintro y ⟨μ,_,s,hy⟩; exact ⟨fun i ↦ (s i : ℂ),hy.weight hr⟩) hx hw
  refine (span_le.mpr ?_) h
  rintro y ⟨⟨μ,hp,s,hy⟩,he⟩
  by_cases hn : y = 0
  · rw [hn]; exact zero_mem _
  have es := unique_weight hn (hy.weight hr) (show wt E r y from he)
  subst s
  refine subset_span ⟨_,(compare_value μ ν).mpr ?_,hy.scalar hr⟩
  rcases hy.bound ν with e|e
  · exact (ht μ hp).2 e |>.trans_eq (congrArg _ e)
  exact (ht μ hp).1.trans_lt e

end Upq.Compact.Split
