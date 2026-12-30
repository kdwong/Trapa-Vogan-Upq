import Upq.Aq.BothBounds

/-! # The traceless part of an alternating tensor with one dual position -/

noncomputable section
open LinearMap Finset Equiv Function
open scoped InnerProductSpace
namespace Upq.Aq.Minor
open Angular Angular.Space
variable {p q d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Compact.Action p q V} {F : Indices d q → V}
  {I : Indices d p} {k l : Fin d}

section
def exchange (k : Fin d) : Perm (Fin p × Indices d p) :=
  let f : Fin p × Indices d p → Fin p × Indices d p :=
    fun (j,I) ↦ (I k,update I k j)
  have hf : Involutive f := fun (j,I) ↦ by simp [f]
  ⟨f,f,hf,hf⟩

theorem sum_exchange {W : Type} [AddCommMonoid W] (k : Fin d)
    (f : Fin p → Indices d p → W) :
    (∑ j, ∑ I, f (I k) (update I k j)) = ∑ j, ∑ I, f j I := by
  have h := Equiv.sum_comp (exchange (p := p) k) (Function.uncurry f)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  exact h

theorem update_swap (I : Indices d p) {k l : Fin d} (h : k ≠ l) (i : Fin p) :
    update (update I k (I l)) l i = update I k i ∘ swap k l := by
  funext j
  by_cases hk : j = k
  · subst j
    simp [h,Ne.symm h]
  by_cases hl : j = l
  · subst j; simp
  simp [hk,hl,swap_apply_of_ne_of_ne hk hl]

variable {Y Z : Fin p → Indices d p → V}
def cap (Y : Fin p → Indices d p → V) (I : Indices d p) (k : Fin d) :=
  ∑ j, Y j (update I k j)

def link (Y : Fin p → Indices d p → V) (j : Fin p) (I : Indices d p) (k : Fin d) :=
  if I k = j then cap Y I k else 0

def Traceless (Z : Fin p → Indices d p → V) := ∀ I k, cap Z I k = 0

def strip (Y : Fin p → Indices d p → V) (j : Fin p) (I : Indices d p) :=
  ((p:ℂ)-d+1) • Y j I - ∑ k, link Y j I k

omit [Module ℂ V] in
theorem cap_update (Y : Fin p → Indices d p → V) (I : Indices d p) (k : Fin d) (i : Fin p) :
    cap Y (update I k i) k = cap Y I k := by simp only [cap,update_idem]

omit [Module ℂ V] in
theorem cap_other (hy : ∀ j, Alt (Y j)) (I : Indices d p) {k l : Fin d} (h : k ≠ l) :
    cap Y (update I k (I l)) l = - cap Y I k := by
  simp only [cap,update_swap I h,fun j ↦ hy j k l h,sum_neg_distrib]

theorem cap_link (hy : ∀ j, Alt (Y j)) (I : Indices d p) (k l : Fin d) :
    ∑ j, link Y j (update I k j) l =
      (if k = l then ((p:ℂ)+1) • cap Y I k else 0) - cap Y I k := by
  by_cases h : k = l
  · subst l
    simp [link,cap_update,add_smul,Nat.cast_smul_eq_nsmul]
  · simp only [link,update_of_ne (Ne.symm h),sum_ite_eq,mem_univ,if_true,if_neg h,zero_sub]
    exact cap_other hy I h

theorem strip_traceless (hy : ∀ j, Alt (Y j)) : Traceless (strip Y) := by
  intro I k
  rw [cap]
  simp only [strip,sum_sub_distrib,← smul_sum]
  rw [sum_comm (s := (univ : Finset (Fin p))) (t := (univ : Finset (Fin d)))]
  simp only [cap_link hy,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,sum_const,
    card_univ,Fintype.card_fin]
  change ((p:ℂ)-d+1) • cap Y I k - _ = _
  rw [← Nat.cast_smul_eq_nsmul ℂ d]
  module
end

section
variable {Y Z : Fin p → Indices d p → V} {H : Sesqui V}
  {f : Fin q → Indices d q → V}

section
/-! ## Orthogonality to tensors obtained by insertion -/

variable (H)

theorem orthogonal (hp : 0 < p) (hz : Traceless Z) (k : Fin d) (X : Indices d p → V)
    (hx : ∀ I j, X (update I k j) = X I) :
    (∑ j, ∑ I, H (if I k = j then X I else 0) (Z j I)) = 0 := by
  rw [sum_comm]
  have he (I : Indices d p) : (∑ j, H (if I k = j then X I else 0) (Z j I)) =
      H (X I) (Z (I k) I) := by
    rw [sum_eq_single (I k)]
    · simp
    · exact fun j _ hj ↦ by simp [Ne.symm hj]
    · simp
  simp only [he]
  have ht := sum_exchange k (fun (_ : Fin p) (I : Indices d p) ↦ H (X I) (Z (I k) I))
  simp only [hx,update_self,sum_const,card_univ,Fintype.card_fin] at ht
  rw [sum_comm] at ht
  have hc (I : Indices d p) : ∑ j, H (X I) (Z j (update I k j)) = 0 := by
    rw [← map_sum,← cap,hz I k,map_zero]
  simp only [hc,sum_const_zero] at ht
  rw [← Nat.cast_smul_eq_nsmul ℂ p] at ht
  exact (smul_eq_zero.mp ht.symm).resolve_left (by exact_mod_cast hp.ne')

def first (E : Compact.Action p q V) (f : Fin q → Indices d q → V)
    (j : Fin p) (I : Indices d p) : V :=
  ∑ a, S E a j (act E I (f a))

def second (E : Compact.Action p q V) (f : Fin q → Indices d q → V)
    (j : Fin p) (I : Indices d p) : V :=
  ∑ a, act E I (fun B ↦ S E a j (f a B))

theorem first_pair (h : TensorPair.MatrixUnits E) (hp : 0 < p) (hz : Traceless Z)
    (hf : ∀ a, Alt (f a)) (hw : ∀ a, Fixed E (f a)) :
    ∑ j, ∑ I, H (first E f j I) (Z j I) =
    ∑ j, ∑ I, H (second E f j I) (Z j I) := by
  have he (a : Fin q) (k : Fin d) :=
    orthogonal H hp hz k (fun I ↦ edge E (d-1) I k a (f a)) (fun I j ↦ edge_update _ _ _ _ _ _ _)
  simp only [first,second,fun a ↦ lower_product h (hf a) (hw a),sum_add_distrib,map_add,
    LinearMap.add_apply,map_sum,LinearMap.sum_apply]
  rw [add_eq_left]
  simp_rw [sum_comm (t := (univ : Finset (Fin q))) (s := (univ : Finset (Indices d p)))]
  simp_rw [sum_comm (t := (univ : Finset (Fin d))) (s := (univ : Finset (Indices d p)))]
  rw [sum_comm (s := (univ : Finset (Fin p)))]
  apply sum_eq_zero
  intro a _
  rw [sum_comm]
  exact sum_eq_zero fun k _ ↦ he a k

theorem second_alt (h : TensorPair.MatrixUnits E) (hf : ∀ a, Alt (f a)) (j : Fin p) :
    Alt (second E f j) := by
  intro k l hkl I
  simp only [second]
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun a _ ↦ act_alt h ((hf a).map (S E a j)) k l hkl I
end

/-! ## The sign of the mixed Gram form -/

theorem strip_pair (H : Sesqui V) (hp : 0 < p) (hz : Traceless Z) (Y : Fin p → Indices d p → V) :
    ∑ j, ∑ I, H (strip Y j I) (Z j I) =
      ((p:ℂ)-d+1) * ∑ j, ∑ I, H (Y j I) (Z j I) := by
  have he (k : Fin d) : ∑ j, ∑ I, H (link Y j I k) (Z j I) = 0 :=
    orthogonal H hp hz k (fun I ↦ cap Y I k) (fun I j ↦ cap_update Y I k j)
  simp only [strip,map_sub,map_sum,map_smulₛₗ,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.sum_apply,map_add,map_natCast,map_one,smul_eq_mul,sum_sub_distrib,← mul_sum]
  rw [sub_eq_self]
  simp_rw [sum_comm (s := (univ : Finset (Indices d p))) (t := (univ : Finset (Fin d)))]
  rw [sum_comm]
  exact sum_eq_zero fun _ _ ↦ he _

theorem strip_nonnegative (hk : ∀ x ≠ 0, 0 < (H x x).re) (hd : d < p) (hy : ∀ j, Alt (Y j)) :
    0 ≤ (∑ j, ∑ I, H (Y j I) (strip Y j I)).re := by
  have hp : 0 < (p:ℝ)-d+1 := by
    have : (d:ℝ) < p := by exact_mod_cast hd
    linarith
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← Complex.re_ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_natCast,Complex.ofReal_natCast,← strip_pair H (by omega) (strip_traceless hy)]
  simp only [Complex.re_sum]
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro I _
  by_cases h : strip Y j I = 0
  · rw [h]; simp
  exact (hk _ h).le

theorem mixed_norm (h : TensorPair.MatrixUnits E) (hk : ∀ x ≠ 0, 0 < (H x x).re)
    (hd : d < p) (hf : ∀ a, Alt (f a)) (hw : ∀ a, Fixed E (f a)) :
    0 ≤ (∑ j, ∑ I, H (first E f j I) (strip (second E f) j I)).re := by
  have hs := second_alt h hf
  rw [first_pair H h (by omega) (strip_traceless hs) hf hw]
  exact strip_nonnegative hk hd hs

section
/-! ## Moving a contraction through the raising operators -/

def raise (E : Compact.Action p q V) (g : Fin p → Indices d q → V)
    (a : Fin q) (B : Indices d q) := ∑ j, R E j a (g j B)

def actEach (E : Compact.Action p q V) (g : Fin p → Indices d q → V)
    (j : Fin p) (I : Indices d p) := act E I (g j)

def removeTrace (m : ℂ) (f : Fin q → Indices d q → V) (a : Fin q) (B : Indices d q) :=
  m • f a B - ∑ k, link f a B k

variable (h : TensorPair.MatrixUnits E) (g : Fin p → Indices d q → V)
include h

theorem raise_plain (I : Indices d p) (a : Fin q) :
    ∑ j, R E j a (actEach E g j I) = act E I (raise E g a) := by
  simp only [actEach,act_comm h]
  rw [← map_sum]
  congr 1
  funext B
  rw [Finset.sum_apply]
  rfl

theorem raise_one (I : Indices d p) (a : Fin q) (k : Fin d) (j : Fin p) :
    R E (I k) a (act E (update I k j) (g j)) =
    act E I (fun B ↦ if B k = a then ∑ c, R E j c (g j (update B k c)) else 0) := by
  rw [act_insert h j I k,map_sum]
  simp only [commute h (I k) j a]
  simp only [omit_insert h,update_eq_self,update_self,
    sum_ite_eq',mem_univ,if_true,act_comm h]
  rw [← map_sum]
  congr 1
  funext B
  rw [Finset.sum_apply]
  by_cases he : B k = a <;> simp only [he,if_true,if_false,map_zero,sum_const_zero]

theorem raise_link (I : Indices d p) (a : Fin q) (k : Fin d) :
    ∑ j, R E j a (link (actEach E g) j I k) =
    act E I (fun B ↦ link (raise E g) a B k) := by
  rw [sum_eq_single (I k)]
  · rw [link,if_pos rfl,cap,map_sum]
    simp only [actEach,raise_one h,← map_sum (act E I)]
    congr 1
    funext B
    simp only [Finset.sum_apply,link,cap,raise,sum_ite_irrel,sum_const_zero]
    rw [sum_comm]
  · exact fun j _ hj ↦ by simp [link,Ne.symm hj]
  · simp

theorem raise_strip (I : Indices d p) (a : Fin q) :
    ∑ j, R E j a (strip (actEach E g) j I) =
    act E I (removeTrace (p-d+1) (raise E g) a) := by
  simp only [strip,map_sub,map_smul,map_sum,sum_sub_distrib,← smul_sum,raise_plain h]
  rw [sum_comm]
  simp only [raise_link h,← map_sum (act E I),← map_smul,← map_sub]
  congr 1
  funext B
  rw [Pi.sub_apply,Pi.smul_apply,Finset.sum_apply]
  rfl
end

/-! ## The mixed product with the unnormalized traceless projection -/

def down (E : Compact.Action p q V) (f : Fin q → Indices d q → V) (j : Fin p) (B : Indices d q) :=
  ∑ a, S E a j (f a B)

theorem second_eq (E : Compact.Action p q V) (f : Fin q → Indices d q → V) :
    second E f = actEach E (down E f) := by
  funext j I
  simp only [actEach,second,← map_sum (act E I)]
  congr 1
  funext B
  rw [Finset.sum_apply]
  rfl

def mixed (E : Compact.Action p q V) (f : Fin q → Indices d q → V) :=
  removeTrace (p-d+1) (raise E (down E f))

theorem mixed_pair (h : TensorPair.MatrixUnits E) (hk : TensorPair.UnitAdjoint E sign H)
    (f : Fin q → Indices d q → V) (I : Indices d p) :
    ∑ j, H (first E f j I) (strip (second E f) j I) =
    - ∑ a, H (act E I (f a)) (act E I (mixed E f a)) := by
  simp only [first,map_sum,LinearMap.sum_apply,second_eq]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  have he (j : Fin p) (x y : V) : H (S E a j x) y = -H x (R E j a y) := by
    rw [S,hk]; simp [sign,R]
  simp only [he,sum_neg_distrib,← map_sum,raise_strip h]
  rfl

theorem mixed_nonpositive (h : TensorPair.MatrixUnits E) (hk : TensorPair.UnitAdjoint E sign H)
    (hh : ∀ x ≠ 0, 0 < (H x x).re) (hd : d < p)
    (hf : ∀ a, Alt (f a)) (hw : ∀ a, Fixed E (f a)) :
    (∑ a, gram E H (f a) (mixed E f a)).re ≤ 0 := by
  have he := mixed_norm h hh hd hf hw
  rw [sum_comm] at he
  simp only [mixed_pair h hk,sum_neg_distrib,Complex.neg_re,Left.nonneg_neg_iff] at he
  unfold gram
  rw [sum_comm]
  exact he

theorem mixed_expand (h : TensorPair.MatrixUnits E) (hw : ∀ a, Fixed E (f a))
    (b : Fin q) (B : Indices d q) :
    raise E (down E f) b B = - ∑ a, quad E p a b (f a B) := by
  simp only [raise,down,map_sum]
  rw [sum_comm,← sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  rw [opposite_sum h (hw a B)]
  by_cases e : a = b <;> simp [e,quad,D,Axes.D,sub_eq_add_neg]
end

end Upq.Aq.Minor

end
