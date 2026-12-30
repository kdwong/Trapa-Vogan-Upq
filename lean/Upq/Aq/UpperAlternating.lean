import Upq.Aq.ExteriorSigns
import Upq.Aq.ScalarPlan

/-! # Alternating arrays and the off-diagonal actions of Section 24 -/

noncomputable section
open LinearMap Finset Equiv Function
open scoped InnerProductSpace
namespace Upq.Aq.Minor
open Angular Angular.Space
variable {p q d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Compact.Action p q V} {F : Indices d q → V}
  {I : Indices d p} {k l : Fin d}

section
abbrev R (E : Compact.Action p q V) (i : Fin p) (b : Fin q) := Contractions.right E i b
abbrev S (E : Compact.Action p q V) (a : Fin q) (j : Fin p) := Contractions.left E a j
abbrev A (E : Compact.Action p q V) (i j : Fin p) := E (.inl i) (.inl j)
abbrev D (E : Compact.Action p q V) (a b : Fin q) := Axes.D E a b

abbrev head (a : Fin p) (I : Indices d p) : Indices (d+1) p := Fin.cons a I

theorem update_head (i : Fin p) (I : Indices d p) (k : Fin d) (j : Fin p) :
    update (head i I) k.succ j = head i (update I k j) := by
  funext b
  induction b using Fin.cases with
  | zero => rw [update_of_ne (Fin.succ_ne_zero _).symm]; rfl
  | succ b => by_cases e : b = k <;> simp [head,e]

theorem sum_heads {W : Type} [AddCommMonoid W] (f : Indices (d+1) p → W) :
    ∑ I, f I = ∑ i, ∑ I, f (head i I) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) ↦ Fin p)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem sum_perm {W : Type} [AddCommMonoid W] (σ : Perm (Fin d)) (f : Indices d p → W) :
    ∑ I, f (I ∘ σ) = ∑ I, f I := (σ.symm.arrowCongr (Equiv.refl (Fin p))).sum_comp f

def Alt (F : Indices d q → V) : Prop :=
  ∀ i j : Fin d, i ≠ j → ∀ B, F (B ∘ swap i j) = -F B

theorem Alt.map (h : Alt F) {W : Type} [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) :
    Alt (fun B ↦ f (F B)) := by
  intro i j hij B
  simp only [h i j hij,map_neg]

omit [Module ℂ V] in
theorem Alt.head_swap {F : Indices (d+1) q → V} (h : Alt F)
    (a : Fin q) (B : Indices d q) (k : Fin d) :
    F (head (B k) (update B k a)) = -F (head a B) := by
  rw [← show head a B ∘ swap 0 k.succ = head (B k) (update B k a) from cons_first_swap a B k,
    h _ _ (Fin.succ_ne_zero _).symm]

omit [Module ℂ V] in
theorem Alt.tail {F : Indices (d+1) q → V} (h : Alt F) (a : Fin q) :
    Alt (fun B ↦ F (head a B)) := by
  intro i j hij B
  dsimp only
  rw [← show head a B ∘ swap i.succ j.succ = head a (B ∘ swap i j) from cons_swap B i j a,
    h _ _ ((Fin.succ_injective _).ne hij)]

theorem Alt.zero (h : Alt F) (hd : q < d) (B : Indices d q) : F B = 0 := by
  obtain ⟨i,j,he,hb⟩ := Fintype.exists_ne_map_eq_of_card_lt B (by simpa using hd)
  have hu : B ∘ swap i j = B := by
    funext k
    by_cases hi : k = i
    · subst k; simp [hb]
    by_cases hj : k = j
    · subst k; simp [hb]
    rw [Function.comp_apply,swap_apply_of_ne_of_ne hi hj]
  have hn := h i j he B
  rw [hu] at hn
  exact (smul_eq_zero.mp (show (2:ℂ) • F B = 0 by rw [two_smul,← sub_neg_eq_add,← hn,sub_self])).resolve_left
    (by norm_num)

def Fixed (E : Compact.Action p q V) (F : Indices d q → V) := ∀ B, FixedUpper E (F B)
theorem Fixed.tail {F : Indices (d+1) q → V} (h : Fixed E F) (a : Fin q) :
    Fixed E (fun B ↦ F (head a B)) := fun _ ↦ h _

variable (E)
def act : {d : ℕ} → Indices d p → (Indices d q → V) →ₗ[ℂ] V
  | 0, _ => LinearMap.proj (Fin.elim0)
  | _d+1, I => ∑ b : Fin q, R E (I 0) b ∘ₗ act (Fin.tail I) ∘ₗ LinearMap.funLeft ℂ V (head b)

def omitAt : {d : ℕ} → Indices d p → Fin d → (Indices d q → V) →ₗ[ℂ] V
  | 0, _, k => k.elim0
  | _d+1, I, k => Fin.cases (∑ b : Fin q, act E (Fin.tail I) ∘ₗ LinearMap.funLeft ℂ V (head b))
    (fun l ↦ ∑ b : Fin q, R E (I 0) b ∘ₗ omitAt (Fin.tail I) l ∘ₗ
      LinearMap.funLeft ℂ V (head b)) k

theorem act_head (i : Fin p) (I : Indices d p) (F : Indices (d+1) q → V) :
    act E (head i I) F = ∑ b, R E i b (act E I (fun B ↦ F (head b B))) := by
  simp [act,LinearMap.sum_apply,head]
  rfl

theorem omit_zero (i : Fin p) (I : Indices d p) (F : Indices (d+1) q → V) :
    omitAt E (head i I) 0 F = ∑ b, act E I (fun B ↦ F (head b B)) := by
  simp [omitAt,LinearMap.sum_apply,head]
  rfl

theorem omit_succ (i : Fin p) (I : Indices d p) (k : Fin d) (F : Indices (d+1) q → V) :
    omitAt E (head i I) k.succ F =
    ∑ b, R E i b (omitAt E I k (fun B ↦ F (head b B))) := by
  simp [omitAt,LinearMap.sum_apply,head]
  rfl
end

section
/-! ## Omission and insertion of a position -/

theorem unhead (I : Indices (d+1) p) : ∃ i J, I = head i J :=
  ⟨I 0,Fin.tail I,(Fin.cons_self_tail _).symm⟩

@[simp] theorem head_zero (i : Fin p) (I : Indices d p) : head i I 0 = i := rfl
@[simp] theorem head_succ (i : Fin p) (I : Indices d p) (k : Fin d) : head i I k.succ = I k :=
  by simp [head]

@[simp] theorem update_first (i : Fin p) (I : Indices d p) (j : Fin p) :
    update (head i I) 0 j = head j I := by simp [head]

theorem omit_update (E : Compact.Action p q V) (I : Indices d p)
    (k : Fin d) (i : Fin p) : omitAt E (update I k i) k = omitAt E I k := by
  induction d with
  | zero => exact k.elim0
  | succ d ih =>
    obtain ⟨j,J,rfl⟩ := unhead I
    apply LinearMap.ext
    intro F
    induction k using Fin.cases with
    | zero => rw [update_first,omit_zero,omit_zero]
    | succ k => simp only [update_head,omit_succ,ih]

variable (h : TensorPair.MatrixUnits E)
include h

theorem commute (i j : Fin p) (b c : Fin q) (x : V) :
    R E i b (R E j c x) = R E j c (R E i b x) := by
  unfold R
  rw [commutator_eq (unit_bracket h _ _ _ _)]
  simp

theorem act_comm (i : Fin p) (b : Fin q) (I : Indices d p) (F : Indices d q → V) :
    R E i b (act E I F) = act E I (fun B ↦ R E i b (F B)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨j,J,rfl⟩ := unhead I
    rw [act_head,act_head,map_sum]
    exact sum_congr rfl fun c _ ↦ by rw [commute h,ih]

theorem omit_insert (i : Fin p) (b : Fin q) (I : Indices d p)
    (k : Fin d) (F : Indices d q → V) :
    R E i b (omitAt E I k F) = act E (update I k i)
      (fun B ↦ if B k = b then ∑ c, F (update B k c) else 0) := by
  induction d with
  | zero => exact k.elim0
  | succ d ih =>
    obtain ⟨j,J,rfl⟩ := unhead I
    induction k using Fin.cases with
    | zero =>
      rw [update_first,omit_zero,act_head,← map_sum (act E J)]
      symm
      rw [sum_eq_single b]
      · simp only [head_zero,if_true,update_first]
        congr 2
        funext B
        simp
      · intro c _ hc
        simp [hc,show (fun _ : Indices d q ↦ (0:V)) = 0 from rfl]
      · simp
    | succ k =>
      rw [update_head,omit_succ,act_head,map_sum]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [commute h,ih]
      simp only [head_succ,update_head]

theorem act_insert (i : Fin p) (I : Indices d p) (k : Fin d) (F : Indices d q → V) :
    act E (update I k i) F =
    ∑ b, R E i b (omitAt E I k (fun B ↦ if B k = b then F B else 0)) := by
  simp only [omit_insert h,update_self,sum_ite_eq',mem_univ,if_true]
  rw [← map_sum]
  congr 1
  ext B
  simp

theorem act_at (I : Indices d p) (k : Fin d) (F : Indices d q → V) :
    act E I F = ∑ b, R E (I k) b (omitAt E I k (fun B ↦ if B k = b then F B else 0)) := by
  rw [← act_insert h,update_eq_self]
end

section
/-! ## The commutativity of the raising operators transfers alternation -/

theorem omit_congr (E : Compact.Action p q V) {G : Indices d q → V}
    (he : ∀ B, ∑ b, F (update B k b) = ∑ b, G (update B k b)) :
    omitAt E I k F = omitAt E I k G := by
  induction d with
  | zero => exact k.elim0
  | succ d ih =>
    obtain ⟨i,I,rfl⟩ := unhead I
    induction k using Fin.cases with
    | zero =>
      rw [omit_zero,omit_zero,← map_sum,← map_sum]
      congr 1
      funext B
      rw [Finset.sum_apply,Finset.sum_apply]
      by_cases hq : Nonempty (Fin q)
      · obtain ⟨b⟩ := hq
        simpa only [update_first] using he (head b B)
      · have : IsEmpty (Fin q) := not_nonempty_iff.mp hq
        simp
    | succ k =>
      rw [omit_succ,omit_succ]
      refine sum_congr rfl fun b _ ↦ congrArg _ (ih ?_)
      intro B
      simpa only [update_head] using he (head b B)

variable (h : TensorPair.MatrixUnits E)
include h

theorem act_exchange {F : Indices (d+1) q → V} (hf : Alt F)
    (i : Fin p) (I : Indices d p) (k : Fin d) :
    act E (head (I k) (update I k i)) F = -act E (head i I) F := by
  rw [act_head,act_head,← sum_neg_distrib]
  simp only [act_insert h i I k]
  conv_rhs =>
    enter [2,x]
    rw [act_at h I k,map_sum,← sum_neg_distrib]
  simp only [map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [commute h,← map_neg,← map_neg,← map_neg]
  refine congrArg _ (congrArg _ (omit_congr E ?_))
  intro B
  simp only [update_self,Pi.neg_apply,sum_neg_distrib,sum_ite_eq',mem_univ,if_true]
  simpa using hf.head_swap b (update B k c) k

theorem act_alt (hf : Alt F) : Alt (fun I ↦ act E I F) := by
  induction d with
  | zero => intro i; exact i.elim0
  | succ d ih =>
    intro k l hkl I
    obtain ⟨i,I,rfl⟩ := unhead I
    dsimp only
    induction k using Fin.cases with
    | zero =>
      induction l using Fin.cases with
      | zero => exact False.elim (hkl rfl)
      | succ l =>
        rw [show head i I ∘ swap 0 l.succ = head (I l) (update I l i) from cons_first_swap i I l]
        exact act_exchange h hf _ _ _
    | succ k =>
      induction l using Fin.cases with
      | zero =>
        rw [swap_comm,show head i I ∘ swap 0 k.succ = head (I k) (update I k i) from cons_first_swap i I k]
        exact act_exchange h hf _ _ _
      | succ l =>
        rw [show head i I ∘ swap k.succ l.succ = head i (I ∘ swap k l) from cons_swap I k l i,
          act_head,act_head,← sum_neg_distrib]
        refine sum_congr rfl fun b _ ↦ ?_
        have he := ih (hf.tail b) k l (fun e ↦ hkl (congrArg Fin.succ e)) I
        dsimp only at he
        rw [he,map_neg]
end

end Upq.Aq.Minor

end
