import Upq.Aq.RankSigns

/-! # The upper determinant line -/

noncomputable section
open LinearMap Finset Equiv Function
open scoped InnerProductSpace
namespace Upq.Aq.Minor
open Angular Angular.Space
variable {p q d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Compact.Action p q V} {F : Indices d q → V}
  {I : Indices d p} {k l : Fin d}
variable {F : Indices p q → V} {f : Fin q → Indices p q → V}

def Character (E : Compact.Action p q V) (w : V) :=
  ∀ i j, A E i j w = if i = j then w else 0

theorem Alt.repeated (h : Alt F) {B : Indices p q} {i j : Fin p}
    (he : i ≠ j) (hb : B i = B j) : F B = 0 := by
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

theorem character (h : TensorPair.MatrixUnits E) (hf : Alt F) (hw : Fixed E F) :
    Character E (act E _root_.id F) := by
  intro i j
  rw [upper_act h hw]
  simp only [id_eq,sum_ite_eq',mem_univ,if_true]
  by_cases e : i = j
  · subst j
    rw [if_pos rfl,show update (_root_.id : Indices p p) i i = _root_.id by exact update_eq_self _ _]
  rw [if_neg e]
  exact (act_alt h hf).repeated (B := update _root_.id j i) e (by simp [e])

def remove (E : Compact.Action p q V) : Compact.Action p q V :=
  fun i j ↦ E i j - (if i = j then (1 : Module.End ℂ V) else 0)

theorem remove_D (E : Compact.Action p q V) (a b : Fin q) (v : V) :
    D (remove E) a b v = D E a b v - if a = b then v else 0 := by
  by_cases he : a = b <;> simp [D,remove,he]

theorem remove_CB (E : Compact.Action p q V) (a b : Fin q) :
    CB (remove E) a b = CB E a b := by simp [remove,CB]

def opposite (E : Compact.Action p q V) (a b : Fin q) : Module.End ℂ V :=
  ∑ j, R E j b * S E a j

theorem opposite_apply (E : Compact.Action p q V) (a b : Fin q) (v : V) :
    opposite E a b v = ∑ j, R E j b (S E a j v) := by
  simp only [opposite,LinearMap.sum_apply,Module.End.mul_apply]

theorem opposite_quad (h : TensorPair.MatrixUnits E) {v : V} (hv : FixedUpper E v)
    (a b : Fin q) : opposite E a b v = -quad E p a b v := by
  rw [opposite_apply,opposite_sum h hv]
  by_cases e : a = b <;> simp [e,quad,D,Axes.D,sub_eq_add_neg]

theorem remove_quad (h : TensorPair.MatrixUnits E) {v : V} (hv : Character E v)
    (z : ℝ) (a b : Fin q) :
    quad (remove E) (1-z) a b v =
      -opposite E a b v + (1-(z:ℂ)-p) •
        (D E a b v - if a = b then (z:ℂ) • v else 0) := by
  have he : CB E a b v = opposite E a b v +
      (p:ℂ) • D E a b v - (if a = b then (p:ℂ) • v else 0) := by
    rw [CB,LinearMap.sum_apply,opposite_apply]
    change ∑ j, S E a j (R E j b v) = _
    simp only [SR h,fun i ↦ hv i i,if_true,sum_sub_distrib,sum_add_distrib,sum_const,
      card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
    split <;> simp
  have hd : Axes.D (remove E) a b v = _ := remove_D E a b v
  rw [quad,remove_CB,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,hd,he]
  by_cases e : a = b <;> simp only [if_true,if_false,e,LinearMap.zero_apply,LinearMap.smul_apply,
    Module.End.one_apply,Complex.ofReal_sub,Complex.ofReal_one] <;> module

theorem old_quad (h : TensorPair.MatrixUnits E) {v : V} (hv : FixedUpper E v)
    (z : ℝ) (a b : Fin q) :
    quad E (-z) a b v =
      -opposite E a b v - ((z:ℂ)+p) • (D E a b v - if a = b then (z:ℂ) • v else 0) := by
  rw [opposite_apply,opposite_sum h hv,quad]
  by_cases e : a = b <;> simp only [e,if_true,if_false,LinearMap.zero_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,Module.End.one_apply,
    Complex.ofReal_neg,Axes.D,D] <;> module

section
/-! ## The two covariance identities of (122) -/

def J (f : Fin q → Indices p q → V) (a : Fin q) (B : Indices p q) :=
  ∑ k, f (B k) (update B k a)

def row (P : Fin q → Fin q → Module.End ℂ V) (f : Fin q → Indices p q → V) (a : Fin q)
    (B : Indices p q) := ∑ b, P a b (f b B)

variable (h : TensorPair.MatrixUnits E)
include h

theorem lower_total (f : Fin q → Indices p q → V) (I : Indices p p) (a : Fin q) :
    ∑ b, D E a b (act E I (f b)) = act E I (row (D E) f a - J f a) := by
  simp only [lower_act h,sum_sub_distrib,← map_sum (act E I),← map_sub]
  congr 1
  funext B
  simp only [Pi.sub_apply,Finset.sum_apply,row,J]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ by rw [sum_ite_eq,if_pos (mem_univ _)]

theorem raised_edge (I : Indices p p) (k : Fin p) (a b : Fin q) (F : Indices p q → V)
    (s : ℂ) :
    R E (I k) b (edge E s I k a F) = act E I (fun B ↦
      if B k = b then (∑ c, D E a c (F (update B k c))) + s • F (update B k a) else 0) := by
  rw [edge,slice,map_add,map_smul,omit_insert h,omit_insert h,update_eq_self,
    ← map_smul,← map_add]
  congr 1
  funext B
  simp only [Pi.add_apply,Pi.smul_apply,update_self,sum_ite_eq',mem_univ,if_true]
  split <;> simp

theorem opposite_minor (hf : Alt F) (hw : Fixed E F) (I : Indices p p) (a b : Fin q) :
    opposite E a b (act E I F) =
    act E I (fun B ↦ opposite E a b (F B)) +
    ∑ k, act E I (fun B ↦
      if B k = b then (∑ c, D E a c (F (update B k c))) + ((p:ℂ)-1) • F (update B k a) else 0) := by
  rw [opposite_apply]
  simp only [lower_product h hf hw,map_add,map_sum,sum_add_distrib,act_comm h]
  congr 1
  · rw [← map_sum]
    congr 1
    funext B
    rw [Finset.sum_apply,opposite_apply]
  · rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_eq_single (I k)]
    · rw [if_pos rfl,raised_edge h]
    · exact fun i _ hi ↦ by simp [Ne.symm hi]
    · simp

theorem opposite_total (hf : ∀ b, Alt (f b)) (hw : ∀ b, Fixed E (f b)) (I : Indices p p)
    (a : Fin q) :
    ∑ b, opposite E a b (act E I (f b)) =
      act E I (row (opposite E) f a + (row (D E) (J f) a + ((p:ℂ)-1) • J f a)) := by
  simp only [fun b ↦ opposite_minor h (hf b) (hw b),sum_add_distrib,← map_sum (act E I),← map_add]
  congr 1
  funext B
  simp only [row,J,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,map_sum]
  congr 1
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true,sum_add_distrib,← smul_sum]
  rw [sum_comm]
end

/-! ## Total alternation in one more position -/

def spread (f : Fin q → Indices p q → V) (B : Indices (p+1) q) := f (B 0) (Fin.tail B)

def exterior (f : Fin q → Indices p q → V) (B : Indices (p+1) q) :=
  spread f B - ∑ k : Fin p, spread f (B ∘ swap 0 k.succ)

omit [Module ℂ V] in
theorem exterior_head (f : Fin q → Indices p q → V) (a : Fin q) (B : Indices p q) :
    exterior f (head a B) = f a B - J f a B := by
  simp only [exterior,spread,head,cons_first_swap,Fin.cons_zero,Fin.tail_cons,J]

omit [Module ℂ V] in
theorem exterior_alt (hf : ∀ b, Alt (f b)) : Alt (exterior f) := by
  have h (B : Indices (p+1) q) (i j : Fin p) (hij : i ≠ j) :
      spread f (B ∘ swap i.succ j.succ) = - spread f B := by
    obtain ⟨a,B,rfl⟩ := unhead B
    simp only [head,Space.cons_swap,spread,Fin.cons_zero,Fin.tail_cons,hf a i j hij]
  have he (B : Indices (p+1) q) (k : Fin p) :
      exterior f (B ∘ swap 0 k.succ) = -exterior f B := by
    have hm (l : Fin p) (hl : l ∈ univ.erase k) :
        spread f ((B ∘ swap 0 k.succ) ∘ swap 0 l.succ) = -spread f (B ∘ swap 0 l.succ) := by
      have hn := (mem_erase.mp hl).1
      rw [← h _ l k hn]
      congr 1
      funext b
      simp only [Function.comp_apply]
      have e := (swap (0:Fin (p+1)) l.succ).injective.swap_apply l.succ k.succ b
      rw [swap_apply_right,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        ((Fin.succ_injective _).ne hn.symm)] at e
      rw [e]
    have hh (C) := add_sum_erase univ (fun l : Fin p ↦ spread f (C ∘ swap 0 l.succ)) (mem_univ k)
    rw [exterior,exterior,← hh,← hh B,sum_congr rfl hm,sum_neg_distrib,
      show (B ∘ swap 0 k.succ) ∘ swap 0 k.succ = B by ext; simp]
    abel
  intro i j hij B
  cases i using Fin.cases <;> cases j using Fin.cases
  · contradiction
  · exact he _ _
  · rw [swap_comm,he]
  · rename_i i j
    have h₁ : ((B ∘ swap 0 i.succ) ∘ swap 0 j.succ) ∘ swap 0 i.succ = B ∘ swap i.succ j.succ := by
      funext b
      simp only [Function.comp_apply]
      have e := (swap (0:Fin (p+1)) i.succ).injective.swap_apply 0 j.succ (swap 0 i.succ b)
      rw [swap_apply_left,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hij.symm] at e
      rw [← e]
      simp
    rw [← h₁,he,he,he,neg_neg]

theorem extra_zero (h : TensorPair.MatrixUnits E) (hf : ∀ b, Alt (f b))
    (hw : ∀ b, Fixed E (f b)) (I : Indices p p) (a : Fin q) :
    act E I (row (quad E p) (f - J f) a) = 0 := by
  have he : Fixed E (exterior f) := by
    intro B i j
    simp only [exterior,spread,map_sub,map_sum,fun b C ↦ hw b C i j,sum_const_zero,sub_self]
  have hh := one_upper h (exterior_alt hf) he I a
  have hz (j : Fin p) : act E (head j I) (exterior f) = 0 :=
    (act_alt h (exterior_alt hf)).zero (by omega) _
  simp only [hz,map_zero,sum_const_zero,neg_zero,exterior_head] at hh
  exact hh.symm

section
/-! ## The polynomial on the determinant line, equation (124) -/

theorem row_sub (P : Fin q → Fin q → Module.End ℂ V)
    (f g : Fin q → Indices p q → V) (a : Fin q) :
    row P (f-g) a = row P f a - row P g a := by
  ext B
  simp only [row,Pi.sub_apply,map_sub,sum_sub_distrib]

theorem row_add (P : Fin q → Fin q → Module.End ℂ V)
    (f g : Fin q → Indices p q → V) (a : Fin q) :
    row P (f+g) a = row P f a + row P g a := by
  ext B
  simp only [row,Pi.add_apply,map_add,sum_add_distrib]

theorem row_smul (P : Fin q → Fin q → Module.End ℂ V) (c : ℂ)
    (f : Fin q → Indices p q → V) (a : Fin q) :
    row P (c • f) a = c • row P f a := by
  ext B
  simp only [row,Pi.smul_apply,map_smul,smul_sum]

theorem fixed_diff (hw : ∀ b, Fixed E (f b)) : ∀ b, Fixed E ((f-J f) b) := by
  intro b B i j
  simp only [Pi.sub_apply,J,map_sub,map_sum,fun c C ↦ hw c C i j,sum_const_zero,sub_self]

variable (h : TensorPair.MatrixUnits E)
include h

theorem row_old (hw : ∀ b, Fixed E (f b)) (z : ℝ) (a : Fin q) :
    row (quad E (-z)) f a = -row (opposite E) f a -
      ((z:ℂ)+p) • (row (D E) f a - (z:ℂ) • f a) := by
  funext B
  simp only [row,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,
    fun b ↦ old_quad h (hw b B) z a b,sum_sub_distrib,← smul_sum,sum_neg_distrib,
    sum_ite_eq,mem_univ,if_true]

theorem row_new (hf : ∀ b, Alt (f b)) (hw : ∀ b, Fixed E (f b)) (z : ℝ) (a : Fin q) :
    (∑ b, quad (remove E) (1-z) a b (act E _root_.id (f b))) =
    act E _root_.id (row (quad E (-z)) f a +
      (row (D E) (f-J f) a - (z:ℂ) • (f-J f) a)) := by
  simp only [fun b ↦ remove_quad h (character h (hf b) (hw b)) z a b,
    sum_add_distrib,sum_neg_distrib,← smul_sum,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
  rw [opposite_total h hf hw,lower_total h,row_old h hw,row_sub,Pi.sub_apply]
  simp only [map_add,map_sub,map_neg,map_smul]
  module

theorem missing (hf : ∀ b, Alt (f b)) (hw : ∀ b, Fixed E (f b)) (a : Fin q) :
    act E _root_.id (row (opposite E) (f-J f) a) = 0 := by
  have he := extra_zero h hf hw _root_.id a
  have hg : row (opposite E) (f-J f) a = -row (quad E p) (f-J f) a := by
    funext B
    simp only [row,Pi.neg_apply,fun b ↦ opposite_quad h (fixed_diff hw b B) a b,sum_neg_distrib]
  rw [hg,map_neg,he,neg_zero]

theorem determinant_poly (hf : ∀ b, Alt (f b)) (hw : ∀ b, Fixed E (f b)) (z : ℝ) (a : Fin q) :
    ((z:ℂ)+p) • (∑ b, quad (remove E) (1-z) a b (act E _root_.id (f b))) =
    act E _root_.id (row (quad E (-z)) (((z:ℂ)+p-1) • f + J f) a) := by
  rw [row_new h hf hw,show ((z:ℂ)+p-1) • f + J f =
      ((z:ℂ)+p) • f - (f-J f) by rw [sub_smul,one_smul]; abel,row_sub (quad E (-z)),row_smul,
    row_old h (fixed_diff hw),map_sub,map_smul,map_add]
  conv_rhs => rw [map_sub,map_neg,missing h hf hw,map_smul]
  module
end

end Upq.Aq.Minor

end
